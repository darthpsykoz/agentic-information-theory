// Exact projective-frame search for dimension-three MDS(3) codes.
// Build: c++ -std=c++17 -O3 exhaust_small_arcs.cpp -o exhaust_small_arcs
// Usage: ./exhaust_small_arcs p degree n [encoded_monic_modulus_low_terms]
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Point = std::array<int, 3>;

struct Field {
    int q;
    std::vector<std::vector<int>> add, mul;
    std::vector<int> neg, inverse;

    Field(int p, int degree, int modulus) : q(1) {
        if (p < 2 || degree < 1)
            throw std::invalid_argument("expected a prime and positive extension degree");
        for (int k = 2; k <= p / k; ++k)
            if (p % k == 0)
                throw std::invalid_argument("characteristic must be prime");
        for (int i = 0; i < degree; ++i) q *= p;
        if (modulus < 0 || modulus >= q)
            throw std::invalid_argument("modulus must encode the low coefficients");
        add.assign(q, std::vector<int>(q));
        mul = add;
        neg.resize(q);
        inverse.resize(q);
        for (int a = 0; a < q; ++a) {
            for (int b = 0; b < q; ++b) {
                int sum = 0;
                for (int x = a, y = b, place = 1; place < q; place *= p) {
                    sum += place * ((x % p + y % p) % p);
                    x /= p;
                    y /= p;
                }
                add[a][b] = sum;
                if (sum == 0) neg[a] = b;
            }
        }
        for (int a = 0; a < q; ++a) {
            for (int b = 0; b < q; ++b) {
                int value = 0, term = a;
                for (int y = b; y; y /= p) {
                    for (int j = 0; j < y % p; ++j)
                        value = add[value][term];
                    int high = term / (q / p);
                    term = term * p % q;
                    for (int j = 0; j < high; ++j)
                        term = add[term][neg[modulus]];
                }
                mul[a][b] = value;
                if (value == 1) inverse[a] = b;
            }
            if (a && !inverse[a])
                throw std::invalid_argument("modulus is reducible");
        }
    }

    Point cross(const Point &a, const Point &b) const {
        Point result;
        for (int i = 0; i < 3; ++i) {
            int j = (i + 1) % 3, k = (i + 2) % 3;
            result[i] = add[mul[a[j]][b[k]]][neg[mul[a[k]][b[j]]]];
        }
        return result;
    }

    int index(const Point &point) const {
        auto [x, y, z] = point;
        if (x) return q * mul[y][inverse[x]] + mul[z][inverse[x]];
        if (y) return q * q + mul[z][inverse[y]];
        if (z) return q * q + q;
        throw std::logic_error("zero is not a projective point");
    }
};

struct Secant {
    int first, second;
    Point line;
};

class Search {
    const Field &field;
    int target, words;
    std::vector<Point> candidates;
    std::vector<Point> arc{{1,0,0}, {0,1,0}, {0,0,1}, {1,1,1}};
    std::vector<Secant> secants;
    std::vector<Point> double_points;
    std::vector<bool> frame_representative;
    std::vector<std::vector<uint64_t>> line_masks;
    std::vector<uint64_t> visited;

    void forbid(std::vector<uint64_t> &allowed, const Point &line) const {
        const auto &mask = line_masks[field.index(line)];
        for (int i = 0; i < words; ++i) allowed[i] &= ~mask[i];
    }

    int dot(const Point &u, const Point &v) const {
        const auto &f = field;
        return f.add[f.add[f.mul[u[0]][v[0]]][f.mul[u[1]][v[1]]]][f.mul[u[2]][v[2]]];
    }

    Point affine(Point image) const {
        assert(image[2] != 0);
        for (int i = 0; i < 2; ++i)
            image[i] = field.mul[image[i]][field.inverse[image[2]]];
        image[2] = 1;
        return image;
    }

    std::vector<bool> frame_orbits() const {
        const auto &f = field;
        std::vector<Point> minimum(f.q * f.q, Point{f.q, f.q, 1});
        std::array<int, 4> permutation{0,1,2,3};
        do {
            const auto &a = arc[permutation[0]];
            const auto &b = arc[permutation[1]];
            const auto &c = arc[permutation[2]];
            const auto &d = arc[permutation[3]];
            const int da = dot(d, f.cross(b,c));
            const int db = dot(d, f.cross(c,a));
            const int dc = dot(d, f.cross(a,b));
            for (const auto &candidate : candidates) {
                const auto [x,y,z] = candidate;
                const int ax = f.mul[da][x], by = f.mul[db][y], cz = f.mul[dc][z];
                Point image;
                for (int i = 0; i < 3; ++i)
                    image[i] = f.add[f.add[f.mul[a[i]][ax]][f.mul[b[i]][by]]][f.mul[c[i]][cz]];
                auto &best = minimum[x * f.q + y];
                best = std::min(best, affine(image));
            }
        } while (std::next_permutation(permutation.begin(), permutation.end()));

        std::vector<bool> representatives(candidates.size());
        for (size_t index = 0; index < candidates.size(); ++index) {
            const Point &candidate = candidates[index];
            if (minimum[candidate[0] * f.q + candidate[1]] != candidate) continue;
            representatives[index] = true;
            // Also allow the fifth point to replace a frame vertex. The displaced
            // vertex then becomes the new fifth point after renormalization.
            for (int swap = 0; swap < 4; ++swap) {
                std::array<Point, 4> frame{arc[0], arc[1], arc[2], arc[3]};
                frame[swap] = candidate;
                const auto &a = frame[0], &b = frame[1], &c = frame[2], &d = frame[3];
                std::array<Point, 3> dual{f.cross(b,c), f.cross(c,a), f.cross(a,b)};
                Point image;
                for (int i = 0; i < 3; ++i)
                    image[i] = f.mul[dot(arc[swap], dual[i])][f.inverse[dot(d, dual[i])]];
                auto [x, y, z] = affine(image);
                assert(z == 1);
                if (minimum[x * f.q + y] < candidate) {
                    representatives[index] = false;
                    break;
                }
            }
        }
        return representatives;
    }

    void add_vertex(int vertex, std::vector<uint64_t> &allowed) {
        for (const auto &entry : double_points)
            forbid(allowed, field.cross(entry, arc[vertex]));
        const auto old_secant_count = secants.size();
        for (int i = 0; i < vertex; ++i) {
            Point line = field.cross(arc[i], arc[vertex]);
            forbid(allowed, line);
            for (size_t j = 0; j < old_secant_count; ++j) {
                const auto &other = secants[j];
                if (other.first == i || other.second == i) continue;
                Point intersection = field.cross(line, other.line);
                int endpoints = (1 << vertex) | (1 << i) |
                                (1 << other.first) | (1 << other.second);
                double_points.push_back(intersection);
                for (int k = 0; k < vertex; ++k)
                    if (!(endpoints & (1 << k)))
                        forbid(allowed, field.cross(intersection, arc[k]));
            }
            secants.push_back({i, vertex, line});
        }
    }

    bool extend(std::vector<uint64_t> allowed) {
        const int vertex = static_cast<int>(arc.size());
        ++visited[vertex];
        if (vertex == target) return true;
        for (int word = 0; word < words; ++word) {
            while (allowed[word]) {
                int bit = __builtin_ctzll(allowed[word]);
                allowed[word] &= allowed[word] - 1;
                int index = 64 * word + bit;
                if (vertex == 4 && !frame_representative[index]) continue;
                arc.push_back(candidates[index]);
                auto next = allowed;
                size_t old_secants = secants.size();
                size_t old_doubles = double_points.size();
                if (vertex + 1 < target) add_vertex(vertex, next);
                if (extend(next)) return true;
                arc.pop_back();
                secants.resize(old_secants);
                double_points.resize(old_doubles);
            }
        }
        return false;
    }

public:
    Search(const Field &f, int size) : field(f), target(size), visited(size + 1) {
        for (int x = 2; x < f.q; ++x)
            for (int y = 2; y < f.q; ++y)
                if (x != y) candidates.push_back({x,y,1});
        frame_representative = frame_orbits();
        words = (candidates.size() + 63) / 64;
        line_masks.assign(f.q * f.q + f.q + 1, std::vector<uint64_t>(words));
        for (size_t i = 0; i < candidates.size(); ++i) {
            const auto [x, y, z] = candidates[i];
            assert(z == 1);
            for (int a = 0; a < f.q; ++a) {
                // The candidate lies on (1,a,-x-ay).
                int b = f.neg[f.add[x][f.mul[a][y]]];
                line_masks[a * f.q + b][i / 64] |= uint64_t(1) << (i % 64);
            }
            line_masks[f.q * f.q + f.neg[y]][i / 64] |= uint64_t(1) << (i % 64);
        }
    }

    void run() {
        std::vector<uint64_t> allowed(words, ~uint64_t(0));
        if (candidates.size() % 64)
            allowed.back() = (uint64_t(1) << (candidates.size() % 64)) - 1;
        for (int i = 0; i < 4; ++i) add_vertex(i, allowed);
        bool found = extend(allowed);
        std::cout << "q=" << field.q << " n=" << target
                  << (found ? " found" : " excluded") << " nodes";
        for (int i = 4; i <= target; ++i) std::cout << ' ' << visited[i];
        std::cout << '\n';
        if (found)
            for (auto [x,y,z] : arc) std::cout << x << ' ' << y << ' ' << z << '\n';
    }
};

int main(int argc, char **argv) {
    if (argc != 4 && argc != 5) return 2;
    int size = std::stoi(argv[3]);
    if (size < 4 || size > 16) return 2;
    const Field field(std::stoi(argv[1]), std::stoi(argv[2]),
                      argc == 5 ? std::stoi(argv[4]) : 0);
    Search(field, size).run();
}
