module
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights.ArithmeticCondition_33
open AlgebraicGeometry CategoryTheory Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety

variable {k : Type} [Field k] {V : Variety k}

private theorem regAtPresheaf {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U) (s : Γ(V.X, U)) :
    RegAt y (V.X.germToFunctionField U s) :=
  ⟨V.X.presheaf.germ U y hy s, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s⟩

private theorem yMemBasicOpen {U : V.X.Opens} [Nonempty U] {y : V.X} (hy : y ∈ U) (s : Γ(V.X, U))
    (h : IsUnitAt y (V.X.germToFunctionField U s)) : y ∈ V.X.basicOpen s := by
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hy s] at h
  exact (V.X.mem_basicOpen s y hy).2 (algebraMapIffIsUnit.1 h)

private theorem germToFunctionFieldIdentity_2 {U U' : V.X.Opens} [Nonempty U] [Nonempty U'] (i : U' ≤ U) (s : Γ(V.X, U)) :
    V.X.germToFunctionField U' (V.X.presheaf.map (homOfLE i).op s) = V.X.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ s

private theorem regAtMembership {U : V.X.Opens} (hU : IsAffineOpen U) [Nonempty U] (s : Γ(V.X, U))
    [Nonempty (V.X.basicOpen s)] (f : V.K) (hf : ∀ y ∈ V.X.basicOpen s, RegAt y f) :
    ∃ e : ℕ, ∀ y ∈ U, RegAt y (V.X.germToFunctionField U s ^ e * f) := by
  obtain ⟨t, rfl⟩ := (rangeIffRegAt (hU.basicOpen s) f).2 hf
  have := hU.isLocalization_basicOpen s
  obtain ⟨e, a, ha⟩ := IsLocalization.Away.surj s t
  have h := congrArg (V.X.germToFunctionField (V.X.basicOpen s)) ha
  simp only [map_mul, map_pow, RingHom.algebraMap_toAlgebra] at h
  rw [germToFunctionFieldIdentity_2, germToFunctionFieldIdentity_2] at h
  refine ⟨e, fun y hy => ?_⟩
  rw [mul_comm, h]
  exact regAtPresheaf hy a

theorem regAtMembership_2 (U : V.X.affineOpens) (W : V.X → V.X.Opens) (hNeInProof : ∃ x, x ∈ U.1)
    (hW : ∀ x ∈ U.1, x ∈ W x) : ∃ (n : ℕ) (x : Fin n → V.X) (g c : Fin n → V.K), (∀ a, x a ∈ U.1) ∧
      (∀ a, ∀ y ∈ U.1, RegAt y (g a) ∧ RegAt y (c a) ∧ (IsUnitAt y (g a) → y ∈ W (x a))) ∧
      ∑ a, c a * g a = 1 ∧ ∀ a f, (∀ y ∈ U.1, y ∈ W (x a) → RegAt y f) →
        ∃ e : ℕ, ∀ y ∈ U.1, RegAt y (g a ^ e * f) := by
  obtain ⟨x₀, hx₀⟩ := hNeInProof
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  have hex : ∀ x : U.1, ∃ s : Γ(V.X, U.1), V.X.basicOpen s ≤ W x ∧ (x : V.X) ∈ V.X.basicOpen s :=
    fun x => hU.exists_basicOpen_le (V := W x) ⟨x, hW x x.2⟩ x.2
  choose σ hLocGt_2 hOneLeAlgebraMap using hex
  have hspanImpl : Ideal.span (Set.range σ) = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨σ ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩, hOneLeAlgebraMap ⟨y, hy⟩⟩
  obtain ⟨n, c, s, hcs⟩ := Submodule.mem_span_set'.1
    (hspanImpl ▸ Submodule.mem_top : (1 : Γ(V.X, U.1)) ∈ Ideal.span (Set.range σ))
  choose p hp using fun a => (s a).2
  refine ⟨n, fun a => (p a : V.X), fun a => V.X.germToFunctionField U.1 (σ (p a)),
    fun a => V.X.germToFunctionField U.1 (c a), fun a => (p a).2,
    fun a y hy => ⟨regAtPresheaf hy _, regAtPresheaf hy _,
      fun hu => hLocGt_2 _ (yMemBasicOpen hy _ hu)⟩, ?_, fun a f hf => ?_⟩
  · have h := congrArg (V.X.germToFunctionField U.1) hcs
    simpa [map_sum, hp, smul_eq_mul] using h
  · have : Nonempty (V.X.basicOpen (σ (p a))) := ⟨⟨_, hOneLeAlgebraMap (p a)⟩⟩
    exact regAtMembership hU _ f fun y hy => hf y (V.X.basicOpen_le _ hy) (hLocGt_2 _ hy)

theorem xMemRegAt {ι : Type} [Finite ι] {x : V.X} (f : ι → V.K)
    (hf : ∀ i, RegAt x (f i)) : ∃ O : V.X.Opens, x ∈ O ∧ ∀ y ∈ O, ∀ i, RegAt y (f i) := by
  choose O hxO hO using fun i => genericPointMemRegAt (hf i)
  refine ⟨⟨⋂ i, (O i : Set V.X), isOpen_iInter_of_finite fun i => (O i).2⟩, Set.mem_iInter.2 hxO,
    fun y hy i => hO i y (Set.mem_iInter.1 hy i)⟩

end Arithmetic.CompleteVarieties.IdealSheafHeights.ArithmeticCondition_33
