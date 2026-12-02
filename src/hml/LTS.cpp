/*
 * LTS.cpp
 * This file is part of hml
 *
 * Copyright (C) 2022 - Giacomo Bergami
 *
 * hml is free software; you can redistribute it and/or modify
 * it under the terms of the GNU General Public License as published by
 * the Free Software Foundation; either version 2 of the License, or
 * (at your option) any later version.
 *
 * hml is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU General Public License for more details.
 *
 * You should have received a copy of the GNU General Public License
 * along with hml. If not, see <http://www.gnu.org/licenses/>.
 */

 
//
// Created by giacomo on 14/02/2022.
//

#include "hml/LTS.h"
#include <unordered_map>

LTS::LTS(const std::unordered_set<size_t> &q, const std::unordered_set<std::string> &a,
         const std::unordered_set<Rel> &r) : Q(q.begin(), q.end()), A(a), R(r) {}

LTS::LTS(const std::unordered_set<Rel> &r) : R{r} {
    std::pair<size_t, std::string> cp;
    for (const auto& ref : R) {
        cp.first = ref.src;
        cp.second = ref.label;
        Q.insert(ref.src);
        Q.insert(ref.dst);
        bdsemIndex[cp].insert(ref.dst);
        A.insert(ref.label);
        byLabel[ref.label].emplace_back(ref.src, ref.dst);
    }
}

StringSet LTS::getstring(const strings &v) const {
    if (std::holds_alternative<bool>(v))
        return A;
    if (std::holds_alternative<Activity>(v)) {
        StringSet out;
        for (const auto& a : A)
            if (std::get<Activity>(v)(a)) out.insert(a);
        return out;
    }
    return std::get<StringSet>(v);
}

bool LTS::in_range(const strings &v, const std::string &a) const {
    if (std::holds_alternative<bool>(v)) return A.contains(a);
    if (std::holds_alternative<Activity>(v)) return std::get<Activity>(v)(a);
    return std::get<StringSet>(v).contains(a);
}

Activity::Activity(std::string n, std::function<bool(const std::string&)> test) : name(std::move(n)) {
    auto memo = std::make_shared<std::unordered_map<std::string, bool>>();
    holds = [memo, test = std::move(test)](const std::string& a) {
        auto it = memo->find(a);
        if (it == memo->end()) it = memo->emplace(a, test(a)).first;
        return it->second;
    };
}

Activity Activity::any_of(const std::vector<Activity>& as) {
    std::string n;
    for (const auto& a : as) n += (n.empty() ? "" : ", ") + a.name;
    return Activity(n, [as](const std::string& l) {
        for (const auto& a : as)
            if (a(l)) return true;
        return false;
    });
}

Activity Activity::named(const std::string& a) { return Activity(a, [a](const std::string& l) { return l == a; }); }

ResultSet LTS::bdsem2(const std::string &a, const ResultSet &sS, bool isAllOf) const {
    // [a]S: the states whose a-successors are all in S (vacuously, those
    // without any); <a>S: the states with an a-successor in S.  Only the
    // a-transitions are visited (byLabel), not every state.
    ResultSet result;
    if (isAllOf) result = Q;
    auto it = byLabel.find(a);
    if (it == byLabel.end()) return result;
    for (const auto& [src, dst] : it->second) {
        if (!Q.contains(src)) continue;
        const bool in = sS.contains(dst);
        if (isAllOf && !in) result.erase(src);
        if (!isAllOf && in) result.insert(src);
    }
    return result;
}

ResultSet LTS::boxsem2(const std::string &a, const ResultSet &sS) const {
    return bdsem2(a, sS, true);
}

ResultSet LTS::diasem2(const std::string &a, const ResultSet &sS) const {
    return bdsem2(a, sS, false);
}


#include <vector>
#include <iostream>
#include <sstream>

// take from http://stackoverflow.com/a/236803/248823
void split(const std::string &s, char delim, std::vector<std::string> &elems) {
    std::stringstream ss;
    ss.str(s);
    std::string item;
    while (std::getline(ss, item, delim)) {
        elems.push_back(item);
    }
}

std::istream&  operator>>(std::istream&  os, Rel &rel) {
    std::string line;
    if (std::getline(os, line))
    {
        std::vector<std::string> row_values;
        split(line, '\t', row_values);
        if (row_values.size() >= 3) {
            rel.src = std::stoul(row_values.at(0));
            rel.label = row_values.at(1);
            rel.dst = std::stoul(row_values.at(2));
        }
    }
    return os;
}
