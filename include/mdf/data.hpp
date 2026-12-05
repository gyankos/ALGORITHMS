// formallogic -- structured values in the extended While language: tuples and tagged unions.
// GNU GPL v3 or later (see COPYING).
//
// A value of an inductive type is a tagged value Type.Ctor(fields) -- the tags of every type
// flattened into one space of qualified names --, a tuple (e1, …, en) its components, the unit
// the empty tuple.  They are values of the numeric tower's Number (Number::Kind::Data), so the
// registers, the stores, the LTSs and the generated code carry them as they carry numbers; on
// them arithmetic is inadmissible and comparison is structural (== and !=).  The operations are
// external functions of one step (Extern::Builtin): the language's constructs compile to them --
//   Type.Ctor(e1, …)      construct (Type.Ctor a constructor with no payload)
//   (e1, …, en)           construct a tuple
//   e.i                   project the i-th field (from 0) of a tuple or of a tagged value's payload
//   e is Type.Ctor        test the tag (1 or 0)
//   unreachable           trap: an inadmissible step
#pragma once

#include <memory>
#include <string>

#include "mdf/syntax.hpp"

namespace mdf::data {

std::shared_ptr<const Extern> construct(const std::string& tag, std::size_t arity);
std::shared_ptr<const Extern> project(std::size_t index);
std::shared_ptr<const Extern> test(const std::string& tag);
std::shared_ptr<const Extern> trap();
/// `x, ok := f(…)`: x := checked(f(…)), ok := defined(f(…)) (Extern::Builtin)
std::shared_ptr<const Extern> checked();
std::shared_ptr<const Extern> defined();

/// e as the language writes it, for a builtin applied to the arguments as written
std::string show(const Extern& x, const std::vector<std::string>& args);

}  // namespace mdf::data
