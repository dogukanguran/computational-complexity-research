"""Exact symbolic identities, counterexample queries and hypothesis boundaries."""
from fractions import Fraction
import sympy as sp
from z3 import Int, Reals, Solver, SolverFor, unsat


def main():
    d, r = sp.symbols("d r")
    difference = sp.Rational(49, 72)*d - (d-r+r**2/(16*(d-3*r/2)))
    factored = (46*d-75*r)*(3*r-d)/(144*(d-3*r/2))
    assert sp.cancel(difference-factored) == 0
    print("SymPy: final geometric factorization verified")

    d, r = Reals("d r")
    constraints = [d > 0, 3*r >= d, 2*r <= d]
    solver = SolverFor("QF_NRA")
    assert solver.check(*constraints, 2*d-3*r <= 0) == unsat
    assert solver.check(*constraints, (46*d-75*r)*(3*r-d) < 0) == unsat
    print("Z3: no nonpositive denominator or negative cleared factor on the interval")

    a, b = Int("a"), Int("b")
    solver = Solver()
    assert solver.check(a*a-a+b*b-b == 0, a != 0, a != 1) == unsat
    print("Z3: integer Booleanity on the two-coordinate negative/cancellation fixture")
    x, y = Fraction(2, 5), Fraction(6, 5)
    assert x*x-x+y*y-y == 0 and x not in (0, 1) and y not in (0, 1)
    assert (1*1+2*2) % 5 == 0
    print("Counterexamples: Booleanity equality over Q, and an integer norm vanishing modulo 5")


if __name__ == "__main__":
    main()
