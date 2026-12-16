import P.ArithmeticMiyaokaYau.FunctionDegrees.Ext
noncomputable section
namespace Arithmetic.EffectiveFormImpl.IrreducibleIrreducibleIffTheory
open MvPolynomial
open scoped Classical

theorem lamGtRange {P : Type} [CardNatAbsCondition P] {D : P → ℕ} (hD : lamInProof D) :
    lamInProof fun π => (Finset.range (D π + 1) ×ˢ Finset.range (D π + 1)).card := by
  simp only [Finset.card_product, Finset.card_range]
  exact (hD.add (lamInProof.const 1)).mul (hD.add (lamInProof.const 1))

theorem boxGt_4 {P : Type} [CardNatAbsCondition P] {D : P → ℕ} (hD : lamInProof D) :
    FormsNcardCondition fun π => Fin (D π + 1) × Fin (D π + 1) := by
  refine ⟨fun _ => inferInstance, ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  exact (hD.add (lamInProof.const 1)).mul (hD.add (lamInProof.const 1))

theorem evalGt_21 (hT : GraphEtaleCoordinatesSubmoduleData) {Γ : EtaleCoordinates} {D : Γ.P → ℕ} {y a} (hD : lamInProof D)
    (hy : ComapDistinctCondition Γ (fun _ => ℕ × ℕ) y) (ha : ComapDistinctCondition Γ (fun _ => Fin 2) a) :
    SubmoduleAckBoundCondition Γ fun π x => eval (a π x) (mNePolynomial (D π) (y π x)) := by
  refine SubmoduleAckBoundCondition.congr (hT.sum (s := fun π => Finset.range (D π + 1) ×ˢ Finset.range (D π + 1))
    (φ := fun π x m => y π x m * a π x 0 ^ m.1 * a π x 1 ^ m.2) (lamGtRange hD) ?_)
    (fun π x => evalEqRange _ _ _)
  intro Γ' ρ j hj
  have hj1 : lamInProof fun π => (j π).1 := (hD.comp ρ.powDvdIdeal).lamInProof_2 fun π => by
    have := hj π; simp only [Finset.mem_product, Finset.mem_range] at this; omega
  have hj2 : lamInProof fun π => (j π).2 := (hD.comp ρ.powDvdIdeal).lamInProof_2 fun π => by
    have := hj π; simp only [Finset.mem_product, Finset.mem_range] at this; omega
  exact hT.mul (hT.mul (hy.denumerableIdentity ρ j) (hT.pow (ha.denumerableIdentity ρ fun _ => 0) hj1)) (hT.pow (ha.denumerableIdentity ρ fun _ => 1) hj2)

theorem pureParGt (hL : PureEtaleCoordinatesSubmoduleData) (hT : GraphEtaleCoordinatesSubmoduleData) {Γ : EtaleCoordinates} {D : Γ.P → ℕ}
    {u : ∀ π, Γ.X π → Fin (D π + 1) × Fin (D π + 1) → ℂ}
    (hu : ComapDistinctCondition Γ (fun π => Fin (D π + 1) × Fin (D π + 1)) u) :
    ComapDistinctCondition Γ (fun _ => ℕ × ℕ) fun π x => ext (D π) (u π x) := by
  apply ComapDistinctCondition.intro
  intro Γ' ρ j
  exact hT.ite (hL.pure fun π => (j π).1 ≤ D (ρ.par π) ∧ (j π).2 ≤ D (ρ.par π))
    (hu.denumerableIdentity ρ fun π => (⟨(j π).1 % (D (ρ.par π) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩,
      ⟨(j π).2 % (D (ρ.par π) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)) hT.zero

theorem zeroGt_8 (hT : GraphEtaleCoordinatesSubmoduleData) {Γ : EtaleCoordinates} : ComapDistinctCondition Γ (fun _ => Fin 2) fun _ _ _ => 0 :=
  ComapDistinctCondition.intro fun _ _ _ => hT.zero

theorem evalDistinct_34 (hL : PureEtaleCoordinatesSubmoduleData) (hT : GraphEtaleCoordinatesSubmoduleData) {Γ : EtaleCoordinates} {D : Γ.P → ℕ} {y} (hD : lamInProof D)
    (hy : ComapDistinctCondition Γ (fun _ => ℕ × ℕ) y) :
    submoduleInProof_43 Γ fun π x => ∃ t : Fin 2 → ℂ, eval t (mNePolynomial (D π) (y π x)) ≠ eval 0 (mNePolynomial (D π) (y π x)) := by
  refine hL.encodeInProof_4 fun Γ' ρ a ha => ?_
  exact hT.ne (evalGt_21 hT (hD.comp ρ.powDvdIdeal) (hy.pull ρ) ha) (evalGt_21 hT (hD.comp ρ.powDvdIdeal) (hy.pull ρ) (zeroGt_8 hT))

theorem submoduleGtTotalDegree (hL : PureEtaleCoordinatesSubmoduleData) (hT : GraphEtaleCoordinatesSubmoduleData) {Γ : EtaleCoordinates} {D : Γ.P → ℕ} {y} (hD : lamInProof D)
    (hy : ComapDistinctCondition Γ (fun _ => ℕ × ℕ) y) : submoduleInProof_43 Γ fun π x => (mNePolynomial (D π) (y π x)).totalDegree ≤ D π := by
  refine submoduleInProof_43.congr (hL.encodeInProof (R := fun π x w => D π < (w.1 : ℕ) + w.2 → y π x ((w.1 : ℕ), (w.2 : ℕ)) = 0)
    (boxGt_4 hD) fun Γ' ρ j => hL.imp
    (hL.pure fun π => D (ρ.par π) < ((j π).1 : ℕ) + (j π).2)
    (hT.eq (hy.denumerableIdentity ρ fun π => (((j π).1 : ℕ), ((j π).2 : ℕ))) hT.zero)) fun π x => ?_
  rw [valueEqZero_632, Prod.forall]

theorem submoduleGtIrreducible (hL : PureEtaleCoordinatesSubmoduleData) (hT : GraphEtaleCoordinatesSubmoduleData) {Γ : EtaleCoordinates} {D : Γ.P → ℕ} {y} (hD : lamInProof D)
    (hy : ComapDistinctCondition Γ (fun _ => ℕ × ℕ) y) :
    submoduleInProof_43 Γ fun π x => Irreducible (mNePolynomial (D π) (y π x)) ∧ (mNePolynomial (D π) (y π x)).totalDegree ≤ D π := by
  have hfac : submoduleInProof_43 Γ fun π x => ∃ u v : Fin (D π + 1) × Fin (D π + 1) → ℂ,
      (∃ t, eval t (mNePolynomial (D π) (ext (D π) u)) ≠ eval 0 (mNePolynomial (D π) (ext (D π) u))) ∧
      (∃ t, eval t (mNePolynomial (D π) (ext (D π) v)) ≠ eval 0 (mNePolynomial (D π) (ext (D π) v))) ∧
      ∀ t, eval t (mNePolynomial (D π) (y π x)) = eval t (mNePolynomial (D π) (ext (D π) u)) * eval t (mNePolynomial (D π) (ext (D π) v)) := by
    refine hL.encodeInProof_4 fun Γ' ρ u hu => ?_
    refine hL.encodeInProof_4 fun Γ'' ρ' v hvImpl => ?_
    have hD' := (hD.comp ρ.powDvdIdeal).comp ρ'.powDvdIdeal
    have hu' := pureParGt hL hT (hu.pull ρ')
    have hv' := pureParGt hL hT hvImpl
    have hy' := (hy.pull ρ).pull ρ'
    refine hL.and (evalDistinct_34 hL hT hD' hu') (hL.and (evalDistinct_34 hL hT hD' hv') ?_)
    refine hL.encodeInProof_3 fun hGt_36 matrixInProof_984 t ht => ?_
    have hD'' := hD'.comp matrixInProof_984.powDvdIdeal
    exact hT.eq (evalGt_21 hT hD'' (hy'.pull matrixInProof_984) ht)
      (hT.mul (evalGt_21 hT hD'' (hu'.pull matrixInProof_984) ht) (evalGt_21 hT hD'' (hv'.pull matrixInProof_984) ht))
  refine submoduleInProof_43.congr (hL.and (submoduleGtTotalDegree hL hT hD hy) (hL.and (evalDistinct_34 hL hT hD hy) (hL.not hfac)))
    fun π x => ?_
  constructor
  · rintro ⟨hi, hd⟩; exact ⟨hd, (evalIdentity_118 hd).1 hi⟩
  · rintro ⟨hd, hi⟩; exact ⟨(evalIdentity_118 hd).2 hi, hd⟩

end Arithmetic.EffectiveFormImpl.IrreducibleIrreducibleIffTheory
