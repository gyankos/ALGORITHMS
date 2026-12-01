#ifndef OPERATIONAL_SEMANTICS_HAS_EQUALITY_H
#define OPERATIONAL_SEMANTICS_HAS_EQUALITY_H

#include<type_traits>

namespace CHECK
{
    /// Whether `a == b` is a valid expression for a const T& a and a const Arg& b.
    /// (Originally https://stackoverflow.com/a/6536204, which dereferenced a null pointer
    /// in an unevaluated context; the requires-expression states the same without it.)
    template<typename T, typename Arg = T>
    struct EqualExists
    {
        enum { value = requires(const T& a, const Arg& b) { a == b; } };
    };
}

#endif //OPERATIONAL_SEMANTICS_HAS_EQUALITY_H
