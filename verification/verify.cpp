// Independent checker. This file does not use the witness search, gcd/unit
// orbit reduction, or bitwise triangle intersection from certify.cpp.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <utility>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <stdexcept>
#include <vector>
#include "decimal.hpp"

using Bits = std::uint64_t;
using Table = std::vector<Bits>;
int words(int modulus) { return (modulus+63)/64; }

bool available(const Table& table, int m, int x, int y) {
    return (table[x*words(m)+y/64] >> (y%64)) & 1;
}

Table candidates(int d) {
    int blocks=words(d);
    Table table(d*blocks, ~Bits{0});
    std::vector<Bits> small(blocks);
    std::vector<int> classes;
    for (int slope=1; slope<d; ++slope) {
        // Multiplication by slope has kernel of size gcd(slope,d).
        // For each small residual all x in one congruence class have that value.
        int step=d/std::gcd(slope,d);
        classes.clear();
        std::fill(small.begin(),small.end(),0);
        int rem=0;
        for (int j=0; j<step; ++j) {
            if (11*rem<=d) {
                classes.push_back(j);
                for (int x=j;x<d;x+=step) small[x/64] |= Bits{1}<<(x%64);
            }
            rem+=slope;
            if (rem>=d) rem-=d;
        }
        if (classes.size()<2) continue;
        for (int j:classes) {
            for (int x=j;x<d;x+=step) small[x/64] ^= Bits{1}<<(x%64);
            for (int x=j;x<d;x+=step) {
                Bits* row=table.data()+x*blocks;
                for (int i=0;i<blocks;++i) row[i]&=~small[i];
            }
            for (int x=j;x<d;x+=step) small[x/64] ^= Bits{1}<<(x%64);
        }
    }
    return table;
}

// An alternative to the six-million-row stream is a small list of centre
// sets, together with their images under multiplication by units mod q.
// Only literal coverage of the input shape is accepted. The shape is fixed.
struct Pattern {
    int period;
    Bits full;
    std::array<Bits, 63> shifts{};
};

std::vector<Pattern> read_catalogue(const char* path) {
    std::ifstream input(path);
    if (!input) throw std::runtime_error("missing centre catalogue");
    std::set<std::pair<int,Bits>> known;
    std::vector<Pattern> result;
    std::string line;
    while (std::getline(input, line)) {
        std::istringstream row(line);
        std::string period_token, seed_token, extra;
        if (!(row >> period_token)) continue;
        unsigned period = 0;
        Bits seed = 0;
        if (!(row >> seed_token) || row >> extra || !parse_decimal(period_token, period) ||
            !parse_decimal(seed_token, seed) || period < 1 || period > 63 || !seed ||
            (seed >> period) || 11 * std::popcount(seed) > 3 * static_cast<int>(period))
            throw std::runtime_error("bad catalogue row");
        const int q = static_cast<int>(period);
        for (int unit=1; unit<=q; ++unit) {
            if (std::gcd(unit,q)!=1) continue;
            Bits image=0;
            for (int j=0;j<q;++j) if ((seed>>j)&1) image |= Bits{1}<<((j*unit)%q);
            if (!known.emplace(q,image).second) continue;
            Pattern pattern{q,(Bits{1}<<q)-1};
            for (int j=0;j<q;++j)
                pattern.shifts[j]=((image<<j)|(image>>(q-j))) & pattern.full;
            result.push_back(pattern);
        }
    }
    if (input.bad() || !input.eof() || result.empty())
        throw std::runtime_error("invalid catalogue");
    return result;
}

bool covered_by_catalogue(const std::vector<Pattern>& candidates,int a,int b,int c,int d) {
    for (const Pattern& pat:candidates) {
        const int q=pat.period;
        const auto& t=pat.shifts;
        if ((t[0]|t[a%q]|t[b%q]|t[c%q]|t[d%q])==pat.full) return true;
    }
    return false;
}

void read_and_check(int d,int a,int b,int c) {
    std::string line, token;
    if (!std::getline(std::cin, line)) throw std::runtime_error("missing certificate row");
    std::istringstream row(line);
    std::array<Bits, 6> fields{};
    for (Bits& field : fields) {
        if (!(row >> token) || !parse_decimal(token, field))
            throw std::runtime_error("invalid certificate integer");
    }
    const auto [dd, aa, bb, cc, period, centers] = fields;
    if (row >> token || dd != Bits(d) || aa != Bits(a) || bb != Bits(b) || cc != Bits(c) ||
        period < 1 || period > 63 || !centers || (centers >> period) ||
        11 * std::popcount(centers) > 3 * static_cast<int>(period))
        throw std::runtime_error("certificate order or density");
    const int q = static_cast<int>(period);
    // Explicitly place each translate using scalar residues (no bit rotation).
    std::array<bool,63> covered{};
    for (int j=0;j<q;++j) if ((centers>>j)&1)
        for (int s:{0,a,b,c,d}) covered[(s+j)%q]=true;
    if (std::find(covered.begin(),covered.begin()+q,false)!=covered.begin()+q)
        throw std::runtime_error("missed residue");
}

int main(int argc,char** argv) try {
    unsigned limit = 2661;
    if (argc > 3 || (argc > 1 && !parse_decimal(argv[1], limit)) || limit < 4 || limit > 2661) {
        std::fprintf(stderr, "usage: verify [diameter 4..2661 [catalogue]]\n");
        return 2;
    }
    const int maxd = static_cast<int>(limit);
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    auto catalogue=argc==3 ? read_catalogue(argv[2]) : std::vector<Pattern>{};
    std::vector<Table> tables(maxd+1);
    unsigned long long count=0;
    for (int d=3;d<=maxd;++d) {
        auto& tab=tables[d];
        tab=candidates(d);
        for (int a=1;2*a<d;++a) {
            // Lexicographic order permits streaming every certificate exactly once.
            std::vector<int> neighbors;
            for (int j=a+1;j<=d-a;++j)
                if (available(tab,d,a,j)) neighbors.push_back(j);
            for (std::size_t j=0;j<neighbors.size();++j) {
                int b=neighbors[j];
                for (std::size_t k=j+1;k<neighbors.size();++k) {
                    int c=neighbors[k];
                    if (!available(tab,d,b,c) || !available(tables[c],c,a,b) ||
                        !available(tables[d-a],d-a,b-a,c-a)) continue;
                    if (std::gcd(std::gcd(a,d),std::gcd(b,c))!=1) continue;
                    if (catalogue.empty()) {
                        read_and_check(d,a,b,c);
                    } else if (!covered_by_catalogue(catalogue,a,b,c,d)) {
                        throw std::runtime_error("uncovered by centre catalogue");
                    }
                    ++count;
                }
            }
        }
    }
    if (!catalogue.empty()) {
        std::printf("diameter <= %d; compact catalogue covers all %llu residual cases\n",maxd,count);
    } else {
        std::string extra;
        if (std::cin >> extra || std::cin.bad() || !std::cin.eof())
            throw std::runtime_error("extra certificate data or read failure");
        std::printf("diameter <= %d; %llu periodic covers individually verified; no missing or extra records\n",maxd,count);
    }
    if (std::fflush(stdout) != 0 || std::ferror(stdout))
        throw std::runtime_error("could not write verification summary");
    return 0;
} catch (const std::exception& error) {
    std::fprintf(stderr, "verification failed: %s\n", error.what());
    return 1;
}
