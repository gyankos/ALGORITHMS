// formallogic -- placement: the activities of the use cases, aligned with the services.
//
// A specification may give the services by name only (`service S at L ontology "O" { }`) and write
// its rules over activities that name no service: `call fire_projectile`, `return fire_projectile`,
// `fire_projectile.team`, `link resolve_hit -> apply_damage`, `intent player : tick_game(1)`.  An
// endpoint that is not a declared service is such an activity.  Placing it means choosing its
// service; it then becomes the function S.f, f its verb (the first word of the activity's name: the
// use cases are named verb_object), and the rules are rewritten with S.f -- after which the code
// generator (spec/generate.hpp) builds the bodies.
//
// The hub ontology (Bergami, the traces of the rules as the hub): each activity is a concept whose
// fields are the data its steps carry in the rules -- its own (parameters, result) and the location
// variables its conditions read or write.  Each candidate service is scored by
//   * the alignment of the activity's name (its words) with the service's name, and
//   * the alignment of the activity's concept with the service's ontology (onto::OntologyAlignment,
//     min-cost max-flow), when the service has one (otherwise 1);
// the cost is the mean of the two.
// The logical constraints filter first: an activity whose return conditions mention the variables of a
// location can be placed only in a service at that location.  The placements are then ordered (after
// Chondamrongkul & Sun: logical satisfaction first, then minimal refactoring, then the cost):
//   1. logical satisfaction: the placement's generated code is deployed and verified (spec::run);
//      the first that is certified, in the order below, is chosen;
//   2. minimal refactoring: the declared services left without any function (dead), then the number
//      of activities sharing a service;
//   3. the total alignment cost.
// An activity none of whose candidates costs at most the threshold (`threshold c;`, default 1: the cost of no alignment at all)
// cannot be placed: the placement, and the deployment, stop.
// GNU GPL v3 or later (see COPYING).
#pragma once

#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

#include "spec/spec.hpp"

namespace spec::place {

/// An activity of the rules, as the hub ontology sees it.
struct Activity {
    std::string name;
    std::vector<std::string> data;          ///< its own data (a.x): parameters, "result"
    std::vector<std::string> variables;     ///< the location variables its conditions mention (qualified)
    std::optional<std::string> location;    ///< the location its return conditions mention (a constraint)
    bool entry = false;                     ///< a user calls it (an intent)
    std::string verb() const;               ///< the function it becomes
};

/// A candidate service for an activity.
struct Candidate {
    std::size_t service = 0;                ///< in the specification's services
    double name_cost = 1;                   ///< 1 - the best bigram similarity of a word of the activity and one of the service
    std::optional<double> hub_cost;         ///< the hub concept's alignment with the service's ontology (normalised)
    double cost() const { return (name_cost + hub_cost.value_or(1.0)) / 2; }  ///< the mean of the two
};

/// A placement: a service per activity.
struct Assignment {
    std::vector<std::size_t> service;       ///< per activity
    std::size_t dead = 0;                   ///< declared services left without any function
    std::size_t shared = 0;                 ///< activities placed where another one is
    double cost = 0;                        ///< the total alignment cost
};

struct Attempt {
    Assignment assignment;
    bool certified = false;
    std::vector<std::string> errors;        ///< why not: the report's errors, the properties that fail
};

struct Failure {
    enum class Kind { no_candidate, over_threshold, none_certified };
    Kind kind;
    std::optional<std::size_t> activity;
    std::string to_string(const std::vector<Activity>& as) const;
};

struct Placement {
    std::vector<Activity> activities;
    std::vector<std::vector<Candidate>> candidates;  ///< per activity, cheapest first
    std::vector<Assignment> ranked;                  ///< in the order they are tried
    std::vector<Attempt> attempts;
    std::optional<std::size_t> chosen;               ///< in attempts
    std::vector<Failure> failures;
    Specification spec;                              ///< the chosen placement's specification (rules with S.f)
    bool ok() const { return chosen.has_value() && failures.empty(); }
    std::string to_string(const Specification& in) const;
};

/// Some endpoint of the rules, or an intent, names no declared service.
bool needs_placement(const Specification& s);

/// The activities, the candidates, and the placements in the order they are to be tried (at most `limit`).
Placement rank(const Specification& s, std::size_t limit = 8);

/// The specification with the activities placed: S.f for every activity in the rules and the intents
/// (the functions are then created by the generator, their APIs open), nothing else changed.
Specification apply(const Specification& s, const std::vector<Activity>& activities, const Assignment& a);

}  // namespace spec::place
