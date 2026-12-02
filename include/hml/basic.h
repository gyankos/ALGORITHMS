/*
 * basic.h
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

#ifndef HML_BASIC_H
#define HML_BASIC_H

#include <string>
#include <variant>
#include <unordered_set>
#include <set>

#include <functional>
#include <memory>
#include <vector>

using Act = bool;
using StringSet = std::unordered_set<std::string>;
using ResultSet = std::set<size_t>;

/// An activity: the set of the actions with some property -- not a list of
/// action names, but whatever the actions are recognised by: "an event e",
/// "a call of S.f", "any call to the service S", "a call from A to B", "an
/// action mentioning abort", … .  The modalities <activity>F and [activity]F
/// range over the transitions whose label has the property.  Two activities
/// are the same when they have the same name.
struct Activity {
    std::string name;
    std::function<bool(const std::string&)> holds;

    Activity() = default;
    /// The test is remembered per label (a label is tested once).
    Activity(std::string name, std::function<bool(const std::string&)> test);
    bool operator()(const std::string& label) const { return holds(label); }
    bool operator==(const Activity& rhs) const { return name == rhs.name; }

    /// The actions in any of the activities ("a, b, …").
    static Activity any_of(const std::vector<Activity>& as);
    /// The action named a (as a plain string label).
    static Activity named(const std::string& a);
};

/// A condition on the states: an atomic proposition of HML modulo a theory
/// (e.g. a data condition on the variables of the configuration a state
/// stands for).  Compared by name.
struct Condition {
    std::string name;
    std::function<bool(size_t)> holds;
    bool operator()(size_t q) const { return holds(q); }
    bool operator==(const Condition& rhs) const { return name == rhs.name; }
};

/// The actions a modality ranges over: a set of names, all of them (Act), or
/// an activity.
using strings = std::variant<StringSet, Act, Activity>;

template <typename S> std::pair<size_t,S> approxim(const S& s, std::function<S(S)>& f, const size_t i) {
    auto tmp = f(s);
    if (s == tmp)
        return {i,s};
    else
        return approxim(tmp, f, i+1);
}



#endif //HML_BASIC_H
