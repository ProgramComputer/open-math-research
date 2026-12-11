#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

namespace {

constexpr int MAX_LIMBS = 5;
constexpr int RADIX = 512;
constexpr int JOINED = RADIX * RADIX;
constexpr int SAFE = 2 * JOINED;
constexpr int MAX_COLUMNS = (64 * MAX_LIMBS + 1) / 3;

struct Count {
    std::array<std::uint64_t, MAX_LIMBS> words{};

    explicit Count(std::uint64_t value = 0) { words[0] = value; }

    void add(const Count &term) {
        bool carry = false;
        for (int i = 0; i < MAX_LIMBS; ++i) {
            const auto a = words[i];
            const auto b = term.words[i];
            const auto sum = a + b;
            const auto next = sum + static_cast<std::uint64_t>(carry);
            carry = (sum < a) || (next < sum);
            words[i] = next;
        }
        if (carry) throw std::overflow_error("integer count exceeds its proved bound");
    }

    void print_hex() const {
        int i = MAX_LIMBS - 1;
        while (i > 0 && words[i] == 0) --i;
        std::cout << std::hex << words[i];
        while (i > 0) {
            std::cout << std::setfill('0') << std::setw(16) << words[--i];
        }
        std::cout << std::dec << std::setfill(' ');
    }
};

using Polynomial = std::vector<Count>;
using Table = std::unordered_map<int, Polynomial>;

void add_shifted(Polynomial &target, const Polynomial &source, int shift) {
    auto required = source.size() + shift;
    if (target.size() < required) target.resize(required);
    for (std::size_t j = 0; j < source.size(); ++j) target[j + shift].add(source[j]);
}

int state_id(bool joined, int top, int bottom, bool safe) {
    if (safe) {
        top = top > 0 ? 1 : 0;
        bottom = bottom > 0 ? 1 : 0;
    }
    return (safe ? SAFE : 0) + (joined ? JOINED : 0) + top * RADIX + bottom;
}

struct State {
    bool safe;
    bool joined;
    int top;
    int bottom;
    explicit State(int id)
        : safe(id >= SAFE), joined((id % SAFE) >= JOINED),
          top((id % JOINED) / RADIX), bottom(id % RADIX) {}
};

struct Components {
    std::array<int, 4> parent{0, 1, 2, 3};
    std::array<int, 4> edge_count;

    explicit Components(State old) : edge_count{old.top, old.bottom, 0, 0} {
        if (old.joined) parent[1] = 0;
    }

    int root(int vertex) const {
        while (parent[vertex] != vertex) vertex = parent[vertex];
        return vertex;
    }

    void take_edge(int left, int right) {
        const int a = root(left);
        const int b = root(right);
        if (a != b) {
            parent[b] = a;
            edge_count[a] += edge_count[b];
        }
        ++edge_count[a];
    }
};

Table next_column(const Table &old_table, int cap, int future_edges) {
    Table table;
    table.reserve(old_table.size() + 1024);
    for (const auto &[old_id, polynomial] : old_table) {
        const State old(old_id);
        for (int mask = 0; mask < 8; ++mask) {
            Components components(old);
            if (mask & 1) components.take_edge(0, 2);
            if (mask & 2) components.take_edge(1, 3);
            if (mask & 4) components.take_edge(2, 3);
            const int top = components.root(2);
            const int bottom = components.root(3);
            int closed = 0;
            bool admissible = true;
            for (int i = 0; i < 4; ++i) {
                if (components.parent[i] != i) continue;
                const int size = components.edge_count[i];
                if (cap && !old.safe && size > cap) {
                    admissible = false;
                    break;
                }
                if (size > 0 && i != top && i != bottom) ++closed;
            }
            if (!admissible) continue;

            const int a = components.edge_count[top];
            const int b = top == bottom ? 0 : components.edge_count[bottom];
            const bool safe = old.safe || (cap && a + b + future_edges <= cap);
            add_shifted(table[state_id(top == bottom, a, b, safe)], polynomial, closed);
        }
    }
    return table;
}

Table compress_prefix(const Table &prefix, int cap, int future_edges) {
    Table table;
    table.reserve(prefix.size());
    for (const auto &[id, polynomial] : prefix) {
        const State s(id);
        assert(!s.safe && s.top <= cap && s.bottom <= cap);
        const bool safe = s.top + s.bottom + future_edges <= cap;
        add_shifted(table[state_id(s.joined, s.top, s.bottom, safe)], polynomial, 0);
    }
    return table;
}

Polynomial close_all(const Table &table) {
    Polynomial result;
    for (const auto &[id, polynomial] : table) {
        const State s(id);
        add_shifted(result, polynomial, (s.top > 0) + (s.bottom > 0));
    }
    return result;
}

struct Task {
    int cap;
    int length;
};

void print_row(Task task, const Polynomial &coefficients) {
    if (coefficients.size() != static_cast<std::size_t>(task.length + 1)) {
        throw std::runtime_error("packing polynomial should have degree equal to the length");
    }
    std::cout << task.cap << ' ' << task.length;
    for (const Count &count : coefficients) {
        std::cout << ' ';
        count.print_hex();
    }
    std::cout << '\n';
}

Table first_column() {
    return {
        {state_id(false, 0, 0, false), {Count(1)}},
        {state_id(true, 1, 0, false), {Count(1)}}
    };
}

}  // namespace

int main() {
    std::map<int, std::vector<Task>> tasks_by_prefix;
    Task task;
    while (std::cin >> task.cap >> task.length) {
        if (task.cap < 1 || task.length < 1 || task.length > MAX_COLUMNS) {
            throw std::runtime_error("task outside the proved integer bound");
        }
        const int prefix = std::min(task.length, (task.cap + 2) / 3);
        tasks_by_prefix[prefix].push_back(task);
    }
    Table uncapped = first_column();
    int prefix_length = 1;
    for (const auto &[needed_prefix, tasks] : tasks_by_prefix) {
        while (prefix_length < needed_prefix) {
            uncapped = next_column(uncapped, 0, 0);
            ++prefix_length;
        }
        for (Task row : tasks) {
            if (row.length == prefix_length) {
                print_row(row, close_all(uncapped));
                continue;
            }
            Table capped = compress_prefix(uncapped, row.cap, 3 * (row.length - prefix_length));
            for (int at = prefix_length + 1; at <= row.length; ++at) {
                capped = next_column(capped, row.cap, 3 * (row.length - at));
            }
            print_row(row, close_all(capped));
        }
    }
}
