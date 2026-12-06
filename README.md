# Rubik's Cube solver

Entry for make.fun `rubiks-cube-solver-01-run-20261206`: one program
(`main.ts`, Node 22, no dependencies) reads 10 scrambled cubes from
`/input/<id>/cube.txt` and writes a solution for each to
`/output/<id>/solution.txt`.

The solver is Kociemba's two-phase algorithm written from its own definitions:
cubie model, twist/flip/slice coordinates, BFS pruning tables, and IDA*
search in both phases. Six searches run per cube (three phase-1 axes by face
relabelling, on the cube and its inverse) sharing one best length, each capped
by a fixed node budget. Budgets are node counts only, never the clock, so two
runs write identical bytes. The budget is set conservatively so the whole set
finishes well inside the 60 second wall even on a slower machine.
