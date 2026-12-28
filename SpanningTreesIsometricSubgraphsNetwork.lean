/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SpanningTreesIsometricSubgraphsNetwork.Main
public import SpanningTreesIsometricSubgraphsNetwork.Remarks
public import SpanningTreesIsometricSubgraphsNetwork.Rounds
public import SpanningTreesIsometricSubgraphsNetwork.Sanity

/-!
# Spanning trees over isometric subgraphs, network substitution, and diamond obstructions

The definitions are in `Defs.lean`. The conjunction of the statements of Parts (I) to (V) is proved in `Main.lean`, from the modules that
prove them one by one. Side remarks of the written proof that no compared theorem uses are in `Remarks.lean`, and
the simultaneous rounds of Proposition 6.4 (iv) are in `Rounds.lean`. The tests of the definitions and the witnesses for the hypotheses are in `Sanity.lean`.
-/
