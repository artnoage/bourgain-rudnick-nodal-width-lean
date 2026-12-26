-- Pruned for the nodal width proof. See PRUNING.md for provenance and the source ranges.
module

public import OAI.NumberTheory.Transcendence.Tensor.Flat.Profile

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

section
variable {X Y : Type}

/-- Euclidean length -/
def eu [Fintype X] (x : X → ℂ) : ℝ := ‖WithLp.toLp 2 x‖

end

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
