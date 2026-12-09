#pragma once

#include <charconv>
#include <string_view>
#include <type_traits>

template <typename UInt>
bool parse_decimal(std::string_view token, UInt& value) {
    static_assert(std::is_unsigned_v<UInt>);
    if (token.empty() || token.front() < '0' || token.front() > '9') return false;
    const char* end = token.data() + token.size();
    const auto [ptr, error] = std::from_chars(token.data(), end, value);
    return ptr == end && error == std::errc{};
}
