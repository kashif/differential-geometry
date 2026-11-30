/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

set_option autoImplicit false

universe u v

namespace DifferentialGeometry.Topology

noncomputable def fundamentalGroupProdEquiv
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃*
      FundamentalGroup X x × FundamentalGroup Y y :=
  MulEquiv.ofBijective
    ((FundamentalGroup.map ContinuousMap.fst (x, y)).prod
      (FundamentalGroup.map ContinuousMap.snd (x, y))) <| by
    constructor
    · intro p q hpq
      have hleft : Path.Homotopic.projLeft p.asHom = Path.Homotopic.projLeft q.asHom :=
        congrArg (fun z => z.1.asHom) hpq
      have hright : Path.Homotopic.projRight p.asHom = Path.Homotopic.projRight q.asHom :=
        congrArg (fun z => z.2.asHom) hpq
      ext
      rw [← Path.Homotopic.prod_projLeft_projRight p.asHom,
        ← Path.Homotopic.prod_projLeft_projRight q.asHom]
      exact congrArg₂ Path.Homotopic.prod hleft hright
    · rintro ⟨p, q⟩
      refine ⟨.of (Path.Homotopic.prod p.asHom q.asHom), ?_⟩
      exact Prod.ext (CategoryTheory.End.ext (Path.Homotopic.projLeft_prod p.asHom q.asHom))
        (CategoryTheory.End.ext (Path.Homotopic.projRight_prod p.asHom q.asHom))

theorem fundamentalGroupProdEquiv_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (p : FundamentalGroup (X × Y) (x, y)) :
    fundamentalGroupProdEquiv x y p =
      (.of (Path.Homotopic.projLeft p.asHom), .of (Path.Homotopic.projRight p.asHom)) := by
  rfl

theorem fundamentalGroupProdEquiv_symm_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (p : FundamentalGroup X x) (q : FundamentalGroup Y y) :
    (fundamentalGroupProdEquiv x y).symm (p, q) = .of (Path.Homotopic.prod p.asHom q.asHom) := by
  apply (fundamentalGroupProdEquiv x y).injective
  rw [MulEquiv.apply_symm_apply]
  exact Prod.ext (CategoryTheory.End.ext (Path.Homotopic.projLeft_prod p.asHom q.asHom).symm)
    (CategoryTheory.End.ext (Path.Homotopic.projRight_prod p.asHom q.asHom).symm)

noncomputable def fundamentalGroupProdRightEquivOfSimplyConnected
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup Y y :=
  MulEquiv.ofBijective (FundamentalGroup.map ContinuousMap.snd (x, y)) <| by
    constructor
    · intro p q hpq
      ext
      rw [← Path.Homotopic.prod_projLeft_projRight p.asHom,
        ← Path.Homotopic.prod_projLeft_projRight q.asHom]
      exact congrArg₂ Path.Homotopic.prod (Subsingleton.elim _ _) (congrArg CategoryTheory.End.asHom hpq)
    · intro q
      refine ⟨.of (Path.Homotopic.prod (1 : FundamentalGroup X x).asHom q.asHom), ?_⟩
      exact CategoryTheory.End.ext (Path.Homotopic.projRight_prod (1 : FundamentalGroup X x).asHom q.asHom)

theorem fundamentalGroupProdRightEquivOfSimplyConnected_toMonoidHom
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (x : X) (y : Y) :
    (↑(fundamentalGroupProdRightEquivOfSimplyConnected x y) :
      FundamentalGroup (X × Y) (x, y) →* FundamentalGroup Y y) =
        FundamentalGroup.map ContinuousMap.snd (x, y) := by
  rfl

theorem fundamentalGroupProdRightEquivOfSimplyConnected_symm_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (x : X) (y : Y) (q : FundamentalGroup Y y) :
    (fundamentalGroupProdRightEquivOfSimplyConnected x y).symm q =
      .of (Path.Homotopic.prod (1 : FundamentalGroup X x).asHom q.asHom) := by
  apply (fundamentalGroupProdRightEquivOfSimplyConnected x y).injective
  rw [MulEquiv.apply_symm_apply]
  exact CategoryTheory.End.ext (Path.Homotopic.projRight_prod (1 : FundamentalGroup X x).asHom q.asHom).symm

end DifferentialGeometry.Topology
