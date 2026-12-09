// Generate every residual case and a verified periodic cover for it.
// The full LF-terminated stream contains 144,187,123 bytes.
#include "periodic.hpp"
#include "decimal.hpp"
#include <cstdio>
#include <vector>

using BadGraph = std::vector<std::vector<Mask>>;

bool is_bad(const BadGraph& graph, int a, int b) {
    return (graph[a][b / 64] >> (b % 64)) & 1;
}

BadGraph bad_graph(int d) {
    BadGraph graph(d, std::vector<Mask>((d + 63) / 64));
    for (int g = 1; g < d; ++g) {
        if (d % g != 0) continue;
        std::vector<std::pair<int,int>> slopes;
        for (int t = 1; t < d; ++t) {
            int residual = t * g % d;
            if (11 * residual <= d) slopes.emplace_back(t, residual);
        }
        std::vector<int> failures;
        for (int b = 1; b < d; ++b) {
            if (b == g) continue;
            bool certified = false;
            for (auto [t, first] : slopes) {
                int second = t * b % d;
                if (11 * second <= d && second != first) {
                    certified = true;
                    break;
                }
            }
            if (!certified) failures.push_back(b);
        }
        // Every residue with gcd(a,d)=g lies in the unit orbit of g.
        std::vector<bool> visited(d);
        for (int unit = 1; unit < d; ++unit) {
            if (std::gcd(unit, d) != 1) continue;
            int a = unit * g % d;
            if (visited[a]) continue;
            visited[a] = true;
            for (int b : failures) {
                int c = unit * b % d;
                graph[a][c / 64] |= Mask{1} << (c % 64);
            }
        }
    }
    return graph;
}

int main(int argc, char** argv) {
    unsigned bound = 2661;
    if (argc > 2 || (argc > 1 && !parse_decimal(argv[1], bound)) || bound < 4 || bound > 2661) {
        std::fprintf(stderr, "usage: certify [diameter 4..2661]\n");
        return 2;
    }
    const int limit = static_cast<int>(bound);
    std::vector<BadGraph> graphs(limit + 1);
    std::uint64_t edges = 0, triangles = 0, cases = 0, fallback = 0;
    int largest_period = 0;
    for (int d = 3; d <= limit; ++d) {
        graphs[d] = bad_graph(d);
        const auto& graph = graphs[d];
        for (int a = 1; a < d; ++a) for (int b = a + 1; b < d; ++b) {
            if (!is_bad(graph, a, b)) continue;
            ++edges;
            for (int block = b / 64; block < int(graph[a].size()); ++block) {
                Mask both = graph[a][block] & graph[b][block];
                if (block == b / 64) both &= (~Mask{0}) << (b % 64);
                while (both) {
                    int c = 64 * block + std::countr_zero(both);
                    both &= both - 1;
                    if (a > d - c) continue;
                    ++triangles;
                    if (!is_bad(graphs[c], a, b)) continue;
                    if (!is_bad(graphs[d - a], b - a, c - a)) continue;
                    if (std::gcd(std::gcd(a,b),std::gcd(c,d)) != 1) continue;
                    Shape s{0,a,b,c,d};
                    Witness w = progression_cover(s);
                    if (!w.period) {
                        ++fallback;
                        w = unrestricted_cover(s);
                    }
                    if (!valid(s, w)) {
                        std::fprintf(stderr,"unverified shape %d %d %d %d\n",a,b,c,d);
                        return 1;
                    }
                    ++cases;
                    largest_period = std::max(largest_period, w.period);
                    if (std::printf("%d %d %d %d %d %llu\n",d,a,b,c,w.period,
                                    static_cast<unsigned long long>(w.centers)) < 0) {
                        std::fprintf(stderr, "could not write certificate stream\n");
                        return 1;
                    }
                }
            }
        }
    }
    if (std::fflush(stdout) != 0 || std::ferror(stdout)) {
        std::fprintf(stderr, "could not flush certificate stream\n");
        return 1;
    }
    std::fprintf(stderr, "diameter <= %d; bad edges %llu; endpoint triangles %llu; "
                 "periodic certificates %llu; unrestricted search %llu; max period %d\n",
                 limit, (unsigned long long)edges, (unsigned long long)triangles,
                 (unsigned long long)cases, (unsigned long long)fallback, largest_period);
    return 0;
}
