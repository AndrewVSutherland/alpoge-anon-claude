module
public import P.EffectiveVojtaInequality.DegreeOneCharPStep.DataAt

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.PrimeCharPCondition_33
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.V.DegreeOneTransfer

namespace PrimeCharPCondition_184

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

omit [Fact p.Prime] in
theorem aevalIdentityEqCoeff_3 (hn : 0 < n) (x : Pt p ι K) (l : ι) :
    ev K (fun _ : ι => n) x ((aevalIdentity p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [aevalIdentity, WittVector.coeff_mk]
  simp only [hn, ↓reduceDIte]
  exact aeval_X _ _

omit [Fact p.Prime] in
theorem grpOverEqAeval (hn : 0 < n) (x : Pt p ι K) (f : MvPolynomial ι K) :
    ev K (fun _ : ι => n) x (grpOver p (fun _ : ι => n) K f) = aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) f := by
  have hc : (ev K (fun _ : ι => n) x).comp (grpOver p (fun _ : ι => n) K) =
      aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOver, aeval_X, map_pow, aeval_X, aevalIdentityEqCoeff_3 hn]
  exact DFunLike.congr_fun hc f

theorem evalIdentity_399 (hn : 0 < n) (x : Pt p ι K) {α : Type} (g : α → ι) (P : MvPolynomial α (WittVector p K)) :
    ev K (fun _ : ι => n) x ((eval₂ (WittVector.map C) (fun l => aevalIdentity p (fun _ : ι => n) K (g l)) P).coeff 0) =
      (eval (fun l => x (g l)) P).coeff 0 := by
  have hl := eval₂_comp_left ((ev K (fun _ : ι => n) x : idealMvPowerSeries K (fun _ : ι => n) →+* K).comp WittVector.constantCoeff)
    (WittVector.map C) (fun l => aevalIdentity p (fun _ : ι => n) K (g l)) P
  have hr := eval₂_comp_left (WittVector.constantCoeff (p := p) (R := K)) (RingHom.id _) (fun l => x (g l)) P
  simp only [RingHom.comp_apply, WittVector.constantCoeff_apply] at hl hr
  refine hl.trans (Eq.trans ?_ hr.symm)
  congr 1
  · ext a
    simp [WittVector.map_coeff, ev]
  · funext l
    exact aevalIdentityEqCoeff_3 hn x (g l)

theorem coeffNeZero_24 {σ μ : Type} {mon : μ → σ →₀ ℕ} {κ : ℕ}
    (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) {f : MvPolynomial σ K} (hf : f ≠ 0)
    (hh : f.IsHomogeneous κ) : (fun j => f.coeff (mon j)) ≠ 0 := by
  obtain ⟨s, hs⟩ := ne_zero_iff.1 hf
  have hd : Finsupp.degree s = κ := by
    by_contra hNeInProof
    exact hs (hh.coeff_eq_zero hNeInProof)
  obtain ⟨j, rfl⟩ := hsurj s hd
  exact fun hc => hs (congrFun hc j)

theorem reduceNeZero [CharP K p] {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (Y : Matrix μ μ K)
    (hY : Y.det ≠ 0) {c : μ → K} (hc : c ≠ 0) : ∃ b, ∑ j, c j * Y b j ^ p ^ m ≠ 0 := by
  have : ExpChar K p := ExpChar.prime (Fact.out)
  set iterateFrobeniusMapMatrix := (iterateFrobenius K p m).mapMatrix Y
  have hdetImpl : iterateFrobeniusMapMatrix.det ≠ 0 := by
    rw [← RingHom.map_det, iterateFrobenius_def]
    exact pow_ne_zero _ hY
  by_contra hallImpl
  push Not at hallImpl
  refine hdetImpl (Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hc, funext fun b => ?_⟩)
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hallImpl b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  simp [iterateFrobeniusMapMatrix, iterateFrobenius_def]

end PrimeCharPCondition_184

open PrimeCharPCondition_184 in
theorem denMon : PrimeCharPCondition_184 := by
  intro p _ K α β σ μ _ _ _ _ n d κ a' E den mon h G x hn hmonImpl hsurj hh hx
  have hEqInProof_34 : ∀ f, ev K _ x (grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => n) K f) =
      aeval (fun l => (x l).coeff 0 ^ p ^ (n - 1)) f := grpOverEqAeval hn x
  have hx' : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧ (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have hi := hx i
    rw [← WittVector.constantCoeff_apply, map_mul, map_mul, map_mul, RingHom.map_det] at hi
    simp only [mul_ne_zero_iff, WittVector.constantCoeff_apply] at hi
    refine ⟨hi.1.1.1, hi.1.1.2, hi.1.2, ?_⟩
    convert hi.2 using 2
    ext b j
    rfl
  have mulLeAdd : ∀ i, ∃ b, ∑ j, (h i).coeff (mon j) * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ (n - 1) ≠ 0 :=
    fun i => reduceNeZero (n - 1) _ (hx' i).2.2.2 (coeffNeZero_24 hsurj (hh i).1 (hh i).2)
  choose b hb using mulLeAdd
  refine ⟨b, ?_⟩
  simp only [denCoeffMon, denInProof_3, grpOverInr, evalWittVector_5, coeffMon, map_mul, map_prod, map_pow, map_sum, map_smul,
    hEqInProof_34, aeval_X, smul_eq_mul, evalIdentity_399 hn x]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (mul_ne_zero ?_ ?_))
    (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (pow_ne_zero _ (hb i))
      (Finset.prod_ne_zero_iff.2 fun i' _ => pow_ne_zero _ (pow_ne_zero _ (hx' i').2.2.1)))
  · exact pow_ne_zero _ (hx' i).1
  · exact pow_ne_zero _ (hx' i).2.1

end Arithmetic.Variants.DegreeOneTransferLemmas.PrimeCharPCondition_33
