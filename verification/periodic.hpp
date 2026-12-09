// Periodic witness construction and checking, adapted from the fixed T14
// check_diameter.cpp. The unrestricted witness search also admits period 44.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>

using Mask = std::uint64_t;
using Shape = std::array<int, 5>;
struct Witness { int period = 0; Mask centers = 0; };
int size(Mask x) { return std::popcount(x); }
int first(Mask x) { return std::countr_zero(x); }
Mask bit(int j) { return Mask{1} << j; }
Mask full(int q) { return bit(q) - 1; }
Mask rotate(Mask x, int q, int j) {
    return ((x << j) | (x >> (q-j))) & full(q);
}

Witness progression_cover(const Shape& s) {
    for (int q = 4; q <= 55; ++q) {
        const int k = 3*q/11;
        Mask pattern = 0;
        for (int x : s) pattern |= bit(x%q);
        if (k * size(pattern) < q) continue;
        // A single arithmetic progression of centers modulo q.
        for (int step=1; step <= q/2; ++step) {
            if (std::gcd(step,q) != 1) continue;
            Mask covered = 0, centers = 0;
            for (int i=0; i<k; ++i) {
                int j=(i*step)%q;
                covered |= rotate(pattern,q,j);
                centers |= bit(j);
            }
            if (covered == full(q)) return {q,centers};
        }
    }
    return {};
}

struct CoverSearch {
    int q;
    std::array<Mask, 64> translates{}, covering_centers{};
    Mask solution = 0;
    CoverSearch(const Shape& s, int period) : q(period) {
        for (int j=0; j<q; ++j) {
            for (int x : s) {
                int target=(j+x)%q;
                translates[j] |= bit(target);
                covering_centers[target] |= bit(j);
            }
        }
    }
    bool find(Mask missing, Mask centers, int left) {
        if (!missing) { solution=centers; return true; }
        if (left == 0 || size(missing) > 5*left) return false;
        int min_gain=std::max(1,size(missing)-5*(left-1));
        Mask available=0;
        for (int j=0; j<q; ++j)
            if (size(missing & translates[j]) >= min_gain) available |= bit(j);
        Mask choices=0;
        int min_count=6;
        for (Mask targets=missing; targets; targets &= targets-1) {
            Mask options=covering_centers[first(targets)] & available;
            if (!options) return false;
            if (size(options) < min_count) { min_count=size(options); choices=options; }
        }
        for (int gain=5; gain>=min_gain; --gain) {
            for (Mask options=choices; options; options &= options-1) {
                int j=first(options);
                if (size(missing & translates[j]) == gain &&
                    find(missing & ~translates[j], centers | bit(j), left-1)) return true;
            }
        }
        return false;
    }
};

Witness unrestricted_cover(const Shape& s) {
    for (int q=4; q<=44; ++q) {
        CoverSearch search(s,q);
        const int k=3*q/11;
        if (k*size(search.translates[0]) < q) continue;
        // Every nonempty periodic cover can be rotated to contain 0.
        if (search.find(full(q) & ~search.translates[0],1,k-1))
            return {q,search.solution};
    }
    return {};
}

// Independent incidence orientation: build covered positions by shifting the
// CENTER set by each of the five labels, not by shifting the pattern by centers.
bool valid(const Shape& s, const Witness& w) {
    if (w.period<1 || w.period>55 || !w.centers ||
        w.centers >> w.period || 11*size(w.centers)>3*w.period) return false;
    Mask covered=0;
    for (int a : s) covered |= rotate(w.centers,w.period,a%w.period);
    return covered==full(w.period);
}
