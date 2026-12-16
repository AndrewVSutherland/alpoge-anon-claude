import P.FunctionFieldValuations.LaurentExpansions.ExistsLift

noncomputable section
namespace Arithmetic.FunctionFieldValuations.PerfectFieldToSubringInjectiveTheory
open IntermediateField TensorProduct SmoothCurve AlgebraicFunctionFields.V

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Δ : BaseRedAlgebraMapOnFunData K L m} {Q : Fin m → valuationSubringInProof K L}
  {k M : Type} [Field k] [Field M] [Algebra k M] {P : Set (ValuationSubring M)}

theorem existsLiftSubmoduleSubfield {R : Subring K} {E N : Type} [Field E] [PerfectField E] [Field N] [Algebra E N] [Algebra E k]
    [Algebra N M] [Algebra E M] [IsScalarTower E N M] [IsScalarTower E k M] [ha : Algebra.IsAlgebraic E k]
    (hN : IsFunctionFieldImpl E N) (ht : adjoin k (Set.range (algebraMap N M)) = ⊤) (Φ : ModelValuationSubringFieldAdjoinData Δ R Q k P)
    (hψ : ∀ a, Φ.ψ a ∈ (algebraMap E k).range) (hχ : ∀ b y, Φ.χ b y ∈ (algebraMap N M).range)
    (hx : Φ.x ∈ (algebraMap N M).range) {P' : Set (ValuationSubring N)} (hP : ∀ O O', Over E O → Over k O' →
      (∀ f, algebraMap N M f ∈ O' ↔ f ∈ O) → (O' ∈ P ↔ O ∈ P')) : Nonempty (ModelValuationSubringFieldAdjoinData Δ R Q E P') := by
  obtain ⟨ψ, hψ⟩ := exists_liftImpl _ _ hψ
  choose χ hχ using fun b => exists_liftImpl _ _ (hχ b)
  obtain ⟨x, hx⟩ := hx
  have := (submoduleSubfield_10.dimensionInProof_13 E N k M hN ha ht).1
  have tr : Transcendental E x := fun c => Φ.tr (hx ▸ (c.algebraMap (A := M)).tower_top k)
  have hi : ∀ b : Bool, algebraMap N M (if b then x⁻¹ else x) = if b then Φ.x⁻¹ else Φ.x := fun b => by
    cases b <;> simp [hx]
  have lamGt_3 : ∀ b : Bool, Transcendental E (if b then x⁻¹ else x) := fun b => by
    cases b
    · exact tr
    · exact fun c => tr (IsAlgebraic.inv_iff.1 c)
  have hc : ∀ b a, χ b (algebraMap R _ a) = algebraMap E N (ψ a) := fun b a => (algebraMap N M).injective (by
    rw [hχ, Φ.const, ← hψ, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
  refine ⟨ψ, χ, x, tr, hc, fun y y' n h => (algebraMap N M).injective ?_, fun b => ?_, fun b => ?_,
    fun b c hc h a O h1 h2 h3 h4 h5 => ?_⟩
  · rw [map_mul, map_pow, hχ, hχ, hx, Φ.overlap y y' n h]
  · have r := Φ.range b
    rw [intermediateFieldEqTop_4, subringEqToSubring] at r ⊢
    refine congrArg _ (aEqB_75 (k := k) (M := M) ?_)
    rw [adjoinIdentity_20, ← isPushoutLeAntisymm compactnessRegSpecialise E N k M hN ha ht _ (lamGt_3 b), hi, ← Set.range_comp,
      ← Subalgebra.toSubring_injective r]
    exact congrArg _ (congrArg _ (funext (hχ b)))
  · let _ := ψ.toAlgebra
    let _ := Φ.ψ.toAlgebra
    have : IsScalarTower R E k := .of_algebraMap_eq fun a => (hψ a).symm
    exact injectiveInProof_134 (k := k) (M := M) (χ b) (hc b) fun Λ h => Φ.inj b Λ fun a y => by rw [h, hχ]
  · obtain ⟨O', hO⟩ := appEqRel (algebraMap N M) O
    have o : Over k O' := overInProof_19 (E := E) fun a => by rw [IsScalarTower.algebraMap_apply E N M, hO]; exact h3 a
    rw [← hP O O' h3 o hO, ← valuationIff_39 hO, hχ]
    exact Φ.marks b c hc h a O' h1 h2 o (hi b ▸ (hO _).2 h4) (hχ b h ▸ uEqSubmodule hO h5)

theorem sMembership [CharZero K] [CharZero k] {n : ℕ} {ρ : Fin n → K} {j : Fin n} (Φ : ModelValuationSubringFieldAdjoinData Δ (natDegreeLtDerivative ρ j) Q k P)
    {T : Set M} (hT : adjoin k T = ⊤) : ∃ s : Set k, s.Finite ∧ ∀ (S₀ : Subfield k) (S : Subfield M), s ⊆ S₀ → T ⊆ S →
      (∀ a ∈ S₀, algebraMap k M a ∈ S) → (∀ a, Φ.ψ a ∈ S₀) ∧ (∀ b y, Φ.χ b y ∈ S) ∧ Φ.x ∈ S := by
  choose s hs hs' using fun z : M => zMemS (k := k) (T := T) (z := z) (by rw [hT]; trivial)
  let c : Fin n → k := fun i => Φ.ψ ⟨ρ i / ρ j, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩
  let z : Bool × Fin Δ.n → M := fun a => Φ.χ a.1 ⟨Δ.e a.2 / Δ.u a.1, genMembership ⟨a.2, rfl⟩⟩
  refine ⟨Set.range c ∪ (s Φ.x ∪ ⋃ a, s (z a)), (Set.finite_range c).union ((hs _).union
    (Set.finite_iUnion fun a => hs _)), fun S₀ S h0 h1 h2 => ?_⟩
  have a : ∀ a, Φ.ψ a ∈ S₀ := tensorProductMemAdjoin Φ.ψ S₀.toSubring (by
    rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
    · have := eq_ratCast (Φ.ψ.comp ((Rat.castHom K).codRestrict (natDegreeLtDerivative ρ j)
        fun q => Subring.subset_closure (.inl ⟨q, rfl⟩))) q
      exact this.symm ▸ SubfieldClass.ratCast_mem S₀ q
    · exact h0 (.inl ⟨i, rfl⟩))
  refine ⟨a, fun b => tensorProductMemAdjoin (Φ.χ b) S.toSubring ?_, hs' _ S h1 fun d hd => h2 d (h0 (.inr (.inl hd)))⟩
  rintro _ (⟨r, hr, rfl⟩ | ⟨i, rfl⟩)
  · exact (Φ.const b ⟨r, hr⟩).symm ▸ h2 _ (a _)
  · exact hs' (z (b, i)) S h1 fun d hd => h2 d (h0 (.inr (.inr (Set.mem_iUnion.2 ⟨_, hd⟩))))

end Arithmetic.FunctionFieldValuations.PerfectFieldToSubringInjectiveTheory
