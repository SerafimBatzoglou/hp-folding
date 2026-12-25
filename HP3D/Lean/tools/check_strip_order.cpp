// Compare a full STEEP candidate with its canonically serialized copy.
// The physical checker still has to check the graph and the footer.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
template<class T> T read(std::ifstream& f) {
    T v;
    if (!f.read(reinterpret_cast<char*>(&v), sizeof(v))) throw std::runtime_error("short file");
    return v;
}

template<class T> T both(std::ifstream& f, std::ifstream& g) {
    auto x = read<T>(f);
    if (x != read<T>(g)) throw std::runtime_error("different values");
    return x;
}

using Bid = std::pair<uint64_t, int16_t>;
Bid next(std::ifstream& f) {
    auto label = read<uint64_t>(f);
    return {label, read<int16_t>(f)};
}
}

int main(int argc, char** argv) {
    long long records = 0, deposits = 0, reordered = 0;
    try {
        if (argc != 3) throw std::runtime_error("expected original and ordered paths");
        std::ifstream f(argv[1], std::ios::binary), g(argv[2], std::ios::binary);
        std::vector<Bid> bids;
        while (both<uint64_t>(f,g) != UINT64_MAX) {
            both<int32_t>(f,g);
            both<int32_t>(f,g);
            auto n = both<uint16_t>(f,g);
            if (n >= 2048) throw std::runtime_error("deposit count");
            bids.resize(n);
            for (auto& p : bids) p = next(f);
            if (!std::is_sorted(bids.begin(),bids.end())) {
                std::sort(bids.begin(),bids.end());
                ++reordered;
            }
            for (auto p : bids)
                if (p != next(g)) throw std::runtime_error("different or unsorted deposit");
            deposits += n;
            ++records;
        }
        if (both<int32_t>(f,g) != 1 || both<int32_t>(f,g) != 256)
            throw std::runtime_error("not a complete STEEP candidate");
        for (int i=0; i<256+256*175; ++i) both<int32_t>(f,g);
        if (f.peek()!=EOF || g.peek()!=EOF || f.bad() || g.bad())
            throw std::runtime_error("bad ending");
        std::cout << records << " records, " << deposits << " deposits, " << reordered
                  << " records reordered, identical footer\n";
    } catch (const std::exception& e) {
        std::cerr << records << ": " << e.what() << "\n";
        return 1;
    }
}
