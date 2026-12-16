import P.ArithmeticMiyaokaYau.FunctionDegrees.SubmoduleGt
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace GraphParTheory
open MvPolynomial FunctionFieldCurves
open scoped Classical

theorem toNatLeCard_3 (hNatDegreeLeN : ArithmeticEffectiveFormCondition_2) {K : Type} [Field K] [Algebra ℂ K] [IrreducibleSubmoduleCondition ℂ K] {ι : Type} (s : Finset ι)
    (f : ι → K) (c : ℕ) (h : ∀ i, toNatInProof ℂ (f i) ≤ c) : toNatInProof ℂ (∑ i ∈ s, f i) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simpa using (hNatDegreeLeN ℂ K).const 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    exact ((hNatDegreeLeN ℂ K).add _ _).trans (by linarith [h j])

theorem toNatLeCard (hNatDegreeLeN : ArithmeticEffectiveFormCondition_2) {K : Type} [Field K] [Algebra ℂ K] [IrreducibleSubmoduleCondition ℂ K] {ι : Type} (s : Finset ι)
    (f : ι → K) (c : ℕ) (h : ∀ i, toNatInProof ℂ (f i) ≤ c) : toNatInProof ℂ (∏ i ∈ s, f i) ≤ s.card * c := by
  induction s using Finset.induction_on with
  | empty => simpa using (hNatDegreeLeN ℂ K).const 1
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    exact ((hNatDegreeLeN ℂ K).mul _ _).trans (by linarith [h j])

theorem fEqS {ι K : Type} (S f : Finset ι → K) (op : K → K → K) (g : ι → K) (h0 : f ∅ = S ∅)
    (hS : ∀ s j, j ∉ s → S (insert j s) = op (S s) (g j)) (hf : ∀ s j, j ∉ s → f (insert j s) = op (f s) (g j)) :
    f = S := by
  funext s
  induction s using Finset.induction_on with
  | empty => exact h0
  | insert j s hj ih => rw [hf _ _ hj, ih, hS _ _ hj]

section
variable (hD : PureEtaleCoordinatesSubmoduleData) (hT : GraphEtaleCoordinatesSubmoduleData) (hK : EtaleCoordinatesSubmonoidEndLamPar)
variable {Γ : EtaleCoordinates} {C : ∀ π, Γ.X π → FieldAlgTopParData}
include hD hT hK

omit hT in
theorem univGt_11 (hC : submonoidEnd Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (hJImpl : FormsNcardCondition J) {φ : ∀ π x, J π → (C π x).K}
    (hφ : ComapDistinctCondition_2 Γ C J φ) (S : ∀ π x, Finset (J π) → (C π x).K) (op : ∀ π x, (C π x).K → (C π x).K → (C π x).K)
    (hopImpl : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) a b, LamToNatCondition Γ' (ρ.expMemC C) a → LamToNatCondition Γ' (ρ.expMemC C) b →
      LamToNatCondition Γ' (ρ.expMemC C) fun π x => op (ρ.par π) (ρ.pt x) (a π x) (b π x))
    (hu : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ), LamToNatCondition Γ' (ρ.expMemC C) fun π x => S (ρ.par π) (ρ.pt x) ∅)
    (hs : ∀ π x s j, j ∉ s → S π x (insert j s) = op π x (S π x s) (φ π x j))
    {e : Γ.P → ℕ} (mapMulMulNeZeroEq : lamInProof e) (hb : ∀ π x s, toNatInProof ℂ (S π x s) ≤ e π) :
    LamToNatCondition Γ C fun π x => S π x Finset.univ := by
  refine hK.graph hC mapMulMulNeZeroEq (fun π x => hb π x _) fun Γ' ρ ψ hψ => ?_
  refine submoduleInProof_43.congr (hK.ex (W := fun π => Finset (J (ρ.par π)))
    (R := fun π x f => f ∅ = S (ρ.par π) (ρ.pt x) ∅ ∧ (∀ sj : Finset (J (ρ.par π)) × J (ρ.par π), sj.2 ∉ sj.1 →
      f (insert sj.2 sj.1) = op (ρ.par π) (ρ.pt x) (f sj.1) (φ (ρ.par π) (ρ.pt x) sj.2)) ∧ ψ π x = f Finset.univ)
    (fun π => e (ρ.par π)) (hC.pull ρ) (mapMulMulNeZeroEq.comp ρ.powDvdIdeal) (fun π x f hf => ⟨f, fun s => ?_, hf⟩)
      fun Γ'' ρ' f hf => ?_)
    fun π x => ⟨fun h => ⟨S (ρ.par π) (ρ.pt x), rfl, fun sj hj => hs _ _ _ _ hj, h⟩, fun ⟨f, h0, h1, h2⟩ => ?_⟩
  · rw [fEqS (S (ρ.par π) (ρ.pt x)) f _ _ hf.1 (fun s j hj => hs _ _ s j hj) fun s j hj => hf.2.1 (s, j) hj]
    exact hb _ _ s
  · have A : submoduleInProof_43 Γ'' fun π x => f π x ∅ = S (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) ∅ :=
      hK.eq (hC.pull (ρ'.trans ρ)) (ComapDistinctCondition_2.denumerableIdentity hf (Hom.reflImpl Γ'') fun _ => ∅) (hu Γ'' (ρ'.trans ρ))
    have B : submoduleInProof_43 Γ'' fun π x => ∀ sj : Finset (J (ρ.par (ρ'.par π))) × J (ρ.par (ρ'.par π)), sj.2 ∉ sj.1 →
        f π x (insert sj.2 sj.1) = op (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) (f π x sj.1)
          (φ (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)) sj.2) :=
      hD.encodeInProof (FormsNcardCondition.inlMemInr (FormsNcardCondition.cMemAdjoin (hJImpl.comp (ρ'.trans ρ).powDvdIdeal)) (hJImpl.comp (ρ'.trans ρ).powDvdIdeal)) fun hGt_38 hPowEqOne_3 sj =>
        submoduleInProof_43.congr (hD.imp (hD.pure (Γ := hGt_38) fun π => (sj π).2 ∉ (sj π).1)
          (hK.eq (hC.pull (hPowEqOne_3.trans (ρ'.trans ρ))) (ComapDistinctCondition_2.denumerableIdentity hf hPowEqOne_3 fun π => insert (sj π).2 (sj π).1)
            (hopImpl hGt_38 (hPowEqOne_3.trans (ρ'.trans ρ)) _ _ (ComapDistinctCondition_2.denumerableIdentity hf hPowEqOne_3 fun π => (sj π).1)
              (ComapDistinctCondition_2.denumerableIdentity hφ (hPowEqOne_3.trans (ρ'.trans ρ)) fun π => (sj π).2)))) fun _ _ => Iff.rfl
    have Cc : submoduleInProof_43 Γ'' fun π x => ψ (ρ'.par π) (ρ'.pt x) = f π x Finset.univ :=
      hK.eq (hC.pull (ρ'.trans ρ)) (hψ.pull ρ') (ComapDistinctCondition_2.denumerableIdentity hf (Hom.reflImpl Γ'') fun _ => Finset.univ)
    exact submoduleInProof_43.congr (hD.and A (hD.and B Cc)) fun _ _ => Iff.rfl
  · rw [h2, fEqS (S (ρ.par π) (ρ.pt x)) f _ _ h0 (fun s j hj => hs _ _ s j hj) fun s j hj => h1 (s, j) hj]

theorem sumGt_16 (hNatDegreeLeN : ArithmeticEffectiveFormCondition_2) (hC : submonoidEnd Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (hJImpl : FormsNcardCondition J)
    {φ : ∀ π x, J π → (C π x).K} (hφ : ComapDistinctCondition_2 Γ C J φ) : LamToNatCondition Γ C fun π x => ∑ j, φ π x j := by
  obtain ⟨c, algebraMapIdentity_3, hc⟩ := hφ.1
  obtain ⟨c', hcInProof_4, hc'⟩ := algebraMapIdentity_3.iocLeB
  exact univGt_11 hD hK hC hJImpl hφ (fun π x s => ∑ j ∈ s, φ π x j) (fun _ _ a b => a + b)
    (fun _ ρ _ _ ha hb => hK.add (hC.pull ρ) ha hb)
    (fun _ ρ => LamToNatCondition.congr (zeroGt_2 hT hK (hC.pull ρ)) fun _ _ => Finset.sum_empty)
    (fun π x s j hj => by rw [Finset.sum_insert hj, add_comm]) (hJImpl.2.mul hcInProof_4) fun π x s =>
      (toNatLeCard_3 hNatDegreeLeN s _ _ fun j => (hc ⟨π, j⟩ x).trans (hc' π j)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ s).trans Nat.card_eq_fintype_card.ge))

theorem prodGt_39 (hNatDegreeLeN : ArithmeticEffectiveFormCondition_2) (hC : submonoidEnd Γ C) {J : Γ.P → Type} [∀ π, Fintype (J π)] (hJImpl : FormsNcardCondition J)
    {φ : ∀ π x, J π → (C π x).K} (hφ : ComapDistinctCondition_2 Γ C J φ) : LamToNatCondition Γ C fun π x => ∏ j, φ π x j := by
  obtain ⟨c, algebraMapIdentity_3, hc⟩ := hφ.1
  obtain ⟨c', hcInProof_4, hc'⟩ := algebraMapIdentity_3.iocLeB
  exact univGt_11 hD hK hC hJImpl hφ (fun π x s => ∏ j ∈ s, φ π x j) (fun _ _ a b => a * b)
    (fun _ ρ _ _ ha hb => hK.mul (hC.pull ρ) ha hb)
    (fun _ ρ => LamToNatCondition.congr (hCompInProof hT hK (hC.pull ρ)) fun _ _ => Finset.prod_empty)
    (fun π x s j hj => by rw [Finset.prod_insert hj, mul_comm]) (hJImpl.2.mul hcInProof_4) fun π x s =>
      (toNatLeCard hNatDegreeLeN s _ _ fun j => (hc ⟨π, j⟩ x).trans (hc' π j)).trans
        (Nat.mul_le_mul_right _ ((Finset.card_le_univ s).trans Nat.card_eq_fintype_card.ge))

theorem powGt_36 (hNatDegreeLeN : ArithmeticEffectiveFormCondition_2) (hC : submonoidEnd Γ C) {φ : ∀ π x, (C π x).K} (hφ : LamToNatCondition Γ C φ) {n : Γ.P → ℕ}
    (matrixInProof_26 : lamInProof n) : LamToNatCondition Γ C fun π x => φ π x ^ n π :=
  LamToNatCondition.congr (prodGt_39 hD hT hK hNatDegreeLeN hC (FormsNcardCondition.fin matrixInProof_26) (φ := fun π x _ => φ π x) (ComapDistinctCondition_2.intro fun _ ρ _ => hφ.pull ρ))
    fun _ _ => (Fin.prod_const _ _).symm

theorem powGt_42 (hNatDegreeLeN : ArithmeticEffectiveFormCondition_2) (hC : submonoidEnd Γ C) {φ : ∀ π x, (C π x).K} (hφ : LamToNatCondition Γ C φ) {n : Γ.P → ℤ}
    (matrixInProof_26 : lamInProof n) : LamToNatCondition Γ C fun π x => φ π x ^ n π :=
  LamToNatCondition.congr (hK.mul hC (powGt_36 hD hT hK hNatDegreeLeN hC hφ (matrixInProof_26.computableGtNatAbs.lamInProof_2 fun π => by omega))
    (hK.inv hC (powGt_36 hD hT hK hNatDegreeLeN hC hφ (matrixInProof_26.computableGtNatAbs.lamInProof_2 fun π => by omega)))) fun _ _ => powEqToNat_3 _ _

theorem aevalGt_4 (hNatDegreeLeN : ArithmeticEffectiveFormCondition_2) (hC : submonoidEnd Γ C) {φ ψ : ∀ π x, (C π x).K} {y : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    {D : Γ.P → ℕ} (explicitBounds_8 : lamInProof D) (hφ : LamToNatCondition Γ C φ) (hψ : LamToNatCondition Γ C ψ) (hy : ComapDistinctCondition Γ (fun _ => ℕ × ℕ) y) :
    LamToNatCondition Γ C fun π x => aeval ![φ π x, ψ π x] (mNePolynomial (D π) (y π x)) := by
  have hJImpl : FormsNcardCondition fun π => Fin (D π + 1) × Fin (D π + 1) :=
    (FormsNcardCondition.fin (explicitBounds_8.add (lamInProof.const 1))).inlMemInr (FormsNcardCondition.fin (explicitBounds_8.add (lamInProof.const 1)))
  refine LamToNatCondition.congr (sumGt_16 hD hT hK hNatDegreeLeN hC hJImpl (φ := fun π x j => algebraMap ℂ _ (y π x ((j.1 : ℕ), (j.2 : ℕ))) *
    φ π x ^ (j.1 : ℕ) * ψ π x ^ (j.2 : ℕ)) (ComapDistinctCondition_2.intro fun Γ' ρ j => ?_)) fun π x => ?_
  · have t1 : lamInProof fun π => ((j π).1 : ℕ) := (explicitBounds_8.comp ρ.powDvdIdeal).lamInProof_2 fun π => Nat.lt_succ_iff.mp (j π).1.isLt
    have t2 : lamInProof fun π => ((j π).2 : ℕ) := (explicitBounds_8.comp ρ.powDvdIdeal).lamInProof_2 fun π => Nat.lt_succ_iff.mp (j π).2.isLt
    exact hK.mul (hC.pull ρ) (hK.mul (hC.pull ρ) (hK.const (hC.pull ρ)
      (ComapDistinctCondition.denumerableIdentity hy ρ fun π => (((j π).1 : ℕ), ((j π).2 : ℕ)))) (powGt_36 hD hT hK hNatDegreeLeN (hC.pull ρ) (hφ.pull ρ) t1))
        (powGt_36 hD hT hK hNatDegreeLeN (hC.pull ρ) (hψ.pull ρ) t2)
  · simp only [mNePolynomial, map_sum, map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [Finset.sum_product, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]

end
end GraphParTheory
end Arithmetic.EffectiveFormImpl

