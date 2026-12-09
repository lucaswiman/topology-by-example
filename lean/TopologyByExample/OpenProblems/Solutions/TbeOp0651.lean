/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups1
public import TopologyByExample.OpenProblems.Solutions.TbeOp0652.Ravsky

/-!
# TBE-OP-0651: a Hausdorff paratopological group need not condense onto a Hausdorff group

We disprove `At242GuranHausdorffParaContinuousIsoToGroup` (Guran's question, Open Problem 2.4.2
of Arhangel'skii and Tkachenko, Hausdorff case). Ravsky's group `RavskyGroup` is a Hausdorff (indeed
regular) paratopological group, yet no continuous homomorphism from it into a Hausdorff
topological group is injective. See `TopologyByExample.OpenProblems.Solutions.TbeOp0652.Ravsky`.

Ravsky's Example 4.1 (Mat. Stud. 16 (2001), p. 47) and its proof, and Guran's Problem 5 (Mat.
Stud. 10 (1998), p. 224), were read directly. The book of Arhangel'skii and Tkachenko was not read
directly: the wording of its Open Problem 2.4.2 was checked only through Tkachenko's 2019 report on
the book's problems and an earlier literature search made with OpenAI's Codex.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0651

open TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups1
open TopologyByExample.OpenProblems.Solutions.TbeOp0652

/-- **TBE-OP-0651** fails: Ravsky's Hausdorff paratopological group admits no continuous
isomorphism onto a Hausdorff topological group. -/
theorem disproved : ¬ At242GuranHausdorffParaContinuousIsoToGroup := by
  intro h
  obtain ⟨H, _, _, f, _, _, hf, hbij⟩ := h RavskyGroup isParatopologicalGroup inferInstance
  exact not_injective f hf hbij.1

end TopologyByExample.OpenProblems.Solutions.TbeOp0651
