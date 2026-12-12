// Each of four private vertices may meet five old spokes and other private
// vertices. A matching rim can be packed with its center and selected.
#pragma once
#include <algorithm>
#include <array>
#include <bit>

class Wing {
    using Mask = unsigned;
    std::array<Mask, 4> adjacent{};
    std::array<signed char, 512> matching_cache{};
    std::array<signed char, 1024> price_cache{};
    Mask active = 0, attached = 0;

    int matching(Mask available) {
        if (!(available & 15)) return 0;
        auto& result = matching_cache[available];
        if (result >= 0) return result;
        const unsigned first = std::countr_zero(available & 15);
        const Mask rest = available ^ (1u << first);
        int best = matching(rest);
        for (Mask v = rest & adjacent[first]; v; v &= v-1)
            best = std::max(best, 1 + matching(rest ^ (v & -v)));
        return result = best;
    }

    int fixed_spokes(Mask occupied, Mask selected) {
        const Mask available = active | ((31 ^ occupied) << 4);
        const int maximum = matching(available);
        int best = std::popcount(active) - maximum;
        // Rims not hit by these old and private spokes must all be packed.
        for (Mask chosen = 0; chosen < 16; ++chosen) {
            if (chosen & ~active) continue;
            const int selected_count = std::popcount(chosen);
            if (selected_count - maximum >= best) continue;
            const Mask unhit = (active ^ chosen) | ((31 ^ selected) << 4);
            Mask unused = available;
            int forced = 0;
            bool legal = true;
            for (Mask vs = unhit & 15; vs && legal; vs &= vs-1) {
                const unsigned i = std::countr_zero(vs);
                const Mask later = adjacent[i] & unhit & ~((2u << i)-1);
                if (!later) continue;
                const Mask ends = (1u << i) | later;
                if (!std::has_single_bit(later) || (unused & ends) != ends) legal = false;
                else { unused ^= ends; ++forced; }
            }
            if (legal) best = std::min(best, selected_count - forced - matching(unused));
        }
        return best;
    }

public:
    explicit Wing(Mask code) {
        for (unsigned i = 0; i < 4; ++i) adjacent[i] = ((code >> (5*i)) & 31) << 4;
        for (unsigned i = 0, bit = 20; i < 4; ++i)
            for (unsigned j = i+1; j < 4; ++j, ++bit)
                if (code & (1u << bit)) {
                    adjacent[i] |= 1u << j;
                    adjacent[j] |= 1u << i;
                }
        for (unsigned i = 0; i < 4; ++i) {
            if (adjacent[i]) active |= 1u << i;
            attached |= adjacent[i] >> 4;
        }
        matching_cache.fill(-1);
        price_cache.fill(9);
    }

    bool legal_private_degrees() const {
        for (Mask row : adjacent)
            if (std::popcount(row) == 1 || std::popcount(row) > 5) return false;
        return true;
    }

    int price(Mask occupied, Mask selected) {
        auto& cached = price_cache[32*occupied + selected];
        if (cached != 9) return cached;
        int best = fixed_spokes(occupied, selected);
        if (best > -matching(active | ((31 ^ occupied) << 4)))
            for (Mask extra = attached & ~selected; extra; extra &= extra-1)
                best = std::min(best, 1 + price(occupied, selected | (extra & -extra)));
        return cached = best;
    }
};
