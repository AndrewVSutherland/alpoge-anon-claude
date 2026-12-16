module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionEtaleCoordinates

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition

namespace NumberFieldSubmoduleCondition_7

theorem isAlgebraicIntermediateField {τ K : Type} [Field K] [CharZero K] {g : ℕ} {y : τ → K} {x : K}
    (hy : AlgebraicIndependent ℚ y) (hx : AlgOfSize g y x) : IsAlgebraic (gen y) x := by
  obtain ⟨H, hH, -, hzeroImpl⟩ := hx
  by_contra hna
  have htrImpl : Transcendental (Algebra.adjoin ℚ (Set.range y)) x := fun halg =>
    hna (IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range y)) halg)
  have hind := (AlgebraicIndependent.option_iff_transcendental hy x).2 htrImpl
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind.eq_zero_of_aeval_eq_zero _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hzeroImpl)
  exact hH (MvPolynomial.map_injective _ (RingHom.injective_int (algebraMap ℤ ℚ)) (by rw [h0, map_zero]))

theorem isAlgebraicInProof_22 {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B)
    {F : IntermediateField ℚ A} {E : IntermediateField ℚ B} (h : ∀ y ∈ F, φ y ∈ E) {x : A}
    (hx : IsAlgebraic F x) : IsAlgebraic E (φ x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  let ψ : F →+* E :=
    { toFun := fun y => ⟨φ y, h y y.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ (a : A) b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ (a : A) b) }
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff ψ.injective).2 hp, ?_⟩
  have hcomp : (algebraMap E B).comp ψ = φ.comp (algebraMap F A) := by ext y; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpx,
    map_zero]

def intermediateFieldInProof_73 {A B : Type} [Field A] [Field B] [CharZero A] [CharZero B] (φ : A →+* B) (M : Subfield B) :
    IntermediateField ℚ A :=
  (Subfield.comap φ M).toIntermediateField fun q => by
    rw [eq_ratCast (algebraMap ℚ A) q]
    show φ q ∈ M
    rw [map_ratCast]
    exact SubfieldClass.ratCast_mem M q

end NumberFieldSubmoduleCondition_7

open NumberFieldSubmoduleCondition_7

theorem indepAlgebraicIndependent : NumberFieldSubmoduleCondition_7 := by
  intro trans indep valueEqZero_23 etaleInProof_16 X g e τ _ S a K' _ _ _ x' hX hT ha heq hind htop hU hallImpl
  have hY : AlgebraicIndependent ℚ (elimInl_4 X S x') := indep X g τ S a K' x' hX hT ha heq hind
  have hu : AlgebraicIndependent ℚ (inlInProof_34 S x') := hY.comp Sum.inl Sum.inl_injective
  have hconst : ∀ k, algebraMap X.K K' (X.c (X.j k)) = x' (.inl (a k)) := by
    intro k
    have h := heq (.inl (a k)) (by simp [mvPolynomialElimInr])
    simp only [mvPolynomialInProof_183, Sum.elim_inl] at h
    split_ifs at h with h1
    · have hk : h1.choose = k := a.injective h1.choose_spec
      rw [hk] at h
      simp [EtaleCoordinates.y] at h
      exact (sub_eq_zero.1 h).symm
    all_goals exact absurd ⟨k, rfl⟩ h1
  refine trans K' (X.γ ⊕ S.γ) S.U S.T (elimAlgebraMap_4 X S x') (inlInProof_34 S x') (elimAlgebraMap_2 X S x') hY ?_ ?_ ?_
  · intro k
    exact IntermediateField.subset_adjoin _ _ ⟨.inr k, rfl⟩
  · rintro (k | j)
    · have hle : gen (X.c ∘ X.j) ≤ intermediateFieldInProof_73 (algebraMap X.K K') (gen (inlInProof_34 S x')).toSubfield := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨k', rfl⟩
        show algebraMap X.K K' (X.c (X.j k')) ∈ gen (inlInProof_34 S x')
        rw [hconst]
        exact IntermediateField.subset_adjoin _ _ ⟨⟨a k', ha k'⟩, rfl⟩
      exact isAlgebraicInProof_22 (algebraMap X.K K') (fun y hy => hle hy) (valueEqZero_23 X g hX k)
    · exact isAlgebraicIntermediateField hu (hU j)
  · let φ := algebraMap X.K K'
    let ι : Fin X.m ⊕ Fin X.s → S.U ⊕ S.T := Sum.elim (fun k => .inl ⟨a k, ha k⟩) fun i => .inr ⟨.inl i, hT i⟩
    have hι : Function.Injective ι := by
      rintro (k | i) (k' | i') h <;> simp [ι] at h ⊢
      all_goals exact h
    have hSubtypeIdentity_5 : ∀ t, elimInl_4 X S x' (ι t) = φ (X.y t) := by
      rintro (k | i)
      · simp [ι, elimInl_4, inlInProof_34, EtaleCoordinates.y, φ, hconst]
      · simp [ι, elimInl_4, elimAlgebraMap_2, EtaleCoordinates.y, φ]
    let M : Subfield K' := (algebraicClosure (gen (elimInl_4 X S x')) K').toSubfield
    have hmem : ∀ z, AlgOfSize e (elimInl_4 X S x') z → z ∈ M := fun z hz =>
      mem_algebraicClosure_iff.2 (isAlgebraicIntermediateField hY hz)
    have hK : ∀ f : X.K, φ f ∈ M := by
      intro f
      have hle : gen (Sum.elim X.c X.w) ≤ intermediateFieldInProof_73 φ M := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        show φ (Sum.elim X.c X.w i) ∈ M
        refine mem_algebraicClosure_iff.2 (isAlgebraicIntermediateField (g := g) hY ?_)
        have hs : AlgOfSize g X.y (Sum.elim X.c X.w i) := by
          rcases i with k | l
          · exact hX.size.1 k
          · exact hX.size.2.1 l
        exact etaleInProof_16 g g _ _ X.K K' φ ι X.y (elimInl_4 X S x') _ hι hSubtypeIdentity_5 le_rfl hs
      exact hle (hX.top ▸ IntermediateField.mem_top)
    have hN : IntermediateField.adjoin X.K (Set.range x') ≤ M.toIntermediateField hK := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      exact hmem _ (hallImpl l)
    intro z
    exact mem_algebraicClosure_iff.1 (hN (htop ▸ IntermediateField.mem_top : z ∈ _))

end Arithmetic.Variants.LogDerivativeLemmas.RenameSubfieldTheory
