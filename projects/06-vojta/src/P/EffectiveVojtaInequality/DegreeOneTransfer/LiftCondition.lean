import P.EffectiveVojtaInequality.FunctionFieldDerivations.VojtaBound
import P.EffectiveVojtaInequality.DegreeOneCharPStep.PderivLogHeight

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V
open Arithmetic.V.EffectiveForm (ValuationCondition Lift Bounded TangentImpl)

namespace LiftCondition_28
open Arithmetic.V.EffectiveForm.HeightBounds.MvPolynomialIsHomogeneousCondition_11

theorem numberFieldNonneg {G G' : ℕ → ℕ} (hT : NumberFieldLogCondition) (hL : Lift G G') (g : ℕ) (F : Type) [Field F]
    [NumberField F] : 2 * sizeMvPolynomial (G (2 ^ g)) F + 2 * (G (3 * g) : ℝ) ≤ sizeMvPolynomial (G' g) F := by
  obtain ⟨-, hmono, hself, -, hmul⟩ := hT F
  have hG := hL.1
  set y := G (G g) with hy
  have h1 : G (2 ^ g) ≤ y := hG.1 (powBoundInProof_422 hG g)
  have h3 : 3 * g ≤ G g := le_trans (by nlinarith) (powBoundInProof_49 hG g)
  have h2 : G (3 * g) ≤ y := hG.1 h3
  have hy4Impl : 4 ≤ y := le_trans (by nlinarith) (powBoundInProof_49 hG (G g))
  have h4 : 4 * y ≤ G' g :=
    calc 4 * y ≤ y * y := Nat.mul_le_mul_right _ hy4Impl
      _ ≤ G y := le_trans (by nlinarith) (powBoundInProof_49 hG y)
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := powBoundInProof_132 hG (by norm_num) g
      _ ≤ G' g := hL.2 g
  have hA : sizeMvPolynomial (G (2 ^ g)) F ≤ sizeMvPolynomial y F := hmono _ _ h1
  have hB : (G (3 * g) : ℝ) ≤ sizeMvPolynomial y F := (Nat.cast_le.2 h2).trans (hself y)
  have hC : ((4 : ℕ) : ℝ) * sizeMvPolynomial y F ≤ sizeMvPolynomial (4 * y) F := hmul y 4
  have hD : sizeMvPolynomial (4 * y) F ≤ sizeMvPolynomial (G' g) F := hmono _ _ h4
  push_cast at hC
  linarith

end LiftCondition_28

open Arithmetic.V.EffectiveForm.HeightBounds.MvPolynomialIsHomogeneousCondition_11 LiftCondition_28 in
theorem liftCondition_18 : LiftCondition_28 := by
  intro hT G G' hL hRootInProof_4 kInProof_3 g n N Φ hN hhom hbdImpl hsingImpl F _ _ x hx hx0
  have hG := hL.1
  have hΦ : Φ ≠ 0 := by
    rintro rfl
    exact one_ne_zero (congrFun (hsingImpl (fun _ => 1) (by simp)) none)
  have hUnivGtGood_2 : N ≤ g := (hhom.totalDegree hΦ).symm.le.trans hbdImpl.1
  have hg2 : g < 2 ^ g := Nat.lt_two_pow_self
  let e : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (.inr ()) .inl
  have he : Function.Injective e := by
    rintro (_ | a) (_ | b) h <;> simp_all [e]
  let x' : Fin n ⊕ Unit → F := Sum.elim (x ∘ some) fun _ => x none
  have hxe : x' ∘ e = x := by funext o; cases o <;> rfl
  have hderImpl : ∀ i, aeval x' (pderiv (e i) (rename e Φ)) = aeval x (pderiv i Φ) := by
    intro i; rw [pderiv_rename he, aeval_rename, hxe]
  set c := aeval x (pderiv none Φ) with hc
  let w : Fin n → F := fun s => -aeval x (pderiv (some s) Φ) / c
  let β : Fin n ⊕ Unit → Unit := fun _ => ()
  have finsuppSingle_53 : IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition β (2 ^ g) (rename e Φ) :=
    ⟨⟨fun _ => N, (isWeightedHomogeneousIffIs β _ _).2 (hhom.rename_isHomogeneous)⟩,
      (totalDegree_rename_le e Φ).trans (hbdImpl.1.trans hg2.le),
      fun α => (coeffLeSupport _ α).trans ((renameBound e Φ).trans hbdImpl.2)⟩
  have hcard : Fintype.card (Fin n ⊕ Unit) ≤ 2 ^ g := by simp; omega
  have hzeroImpl : ∀ i : Unit, aeval x' ((fun _ => rename e Φ) i : MvPolynomial (Fin n ⊕ Unit) ℤ) = 0 := by
    intro _; rw [aeval_rename, hxe, hx]
  have hdetImpl : (Matrix.of fun i j : Unit => aeval x' (pderiv (.inr j) ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ))).det ≠ 0 := by
    rw [Matrix.det_unique]; exact (hderImpl none).trans_ne hx0
  have hv1 : ∀ s t, fieldIdentity w s (.inl t) = if s = t then 1 else 0 := fun _ _ => rfl
  have hv2Impl : ∀ s (i : Unit), ∑ l, fieldIdentity w s l * aeval x' (pderiv l ((fun _ => rename e Φ) i :
      MvPolynomial (Fin n ⊕ Unit) ℤ)) = 0 := by
    intro s _
    rw [Fintype.sum_sum_type]
    simp only [fieldIdentity, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    change aeval x' (pderiv (e (some s)) (rename e Φ)) + w s * aeval x' (pderiv (e none) (rename e Φ)) = 0
    rw [hderImpl, hderImpl, ← hc]
    simp only [w]
    field_simp
    ring
  rcases kInProof_3 (2 ^ g) (Fin n) Unit Unit β (fun _ => rename e Φ) hcard (fun _ => finsuppSingle_53) F x' (fieldIdentity w)
    ⟨hzeroImpl, hdetImpl, hv1, hv2Impl⟩ with ⟨H, hH0, ⟨⟨k, hk⟩, hdegImpl, hcoeff⟩, hAevalIdentity_5⟩ | hP
  · left
    obtain ⟨h1, h2⟩ := powBoundInProof_362 hG (g := g) (n := n) (by omega)
    refine ⟨H, k (), hH0, (isWeightedHomogeneousIffIs _ H k).1 hk,
      ⟨hdegImpl.trans (h1.trans (hL.2 g)), ?_⟩, hAevalIdentity_5⟩
    calc l1InProof H ≤ (G (2 ^ g) + 1) ^ (n + 1) := boundedDegree_22 H hdegImpl hcoeff
      _ ≤ 2 ^ G^[99] g := h2
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) (hL.2 g)
  · right
    let φ : Fin n ⊕ Unit → {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} :=
      Sum.elim (fun j => ⟨matrixInProof_75 j, rfl⟩) fun _ => ⟨Sum.inl, rfl⟩
    let f : Fin n ⊕ Unit → MvPolynomial (Fin n ⊕ Unit) ℤ :=
      Sum.elim (fun j => pderiv (.inl j) (rename e Φ)) fun u => -pderiv (.inr u) (rename e Φ)
    have hfP : (fun k => aeval x' (f k)) = (-c) • ((fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
        (Matrix.of fun s t => fieldIdentity w s (I.1 t)).det) ∘ φ) := by
      funext k
      rcases k with j | u
      · change aeval x' (pderiv (e (some j)) (rename e Φ)) = -c * (Matrix.of fun s t => fieldIdentity w s (matrixInProof_75 j t)).det
        rw [hderImpl, matrixIdentity_656]
        simp only [w]
        field_simp
      · change aeval x' (-pderiv (e none) (rename e Φ)) = -c * (Matrix.of fun s t => fieldIdentity w s (.inl t)).det
        rw [map_neg, hderImpl, matrixEqOne_64, ← hc, mul_one]
    have hUnivEqBy : Fintype.card (Fin n ⊕ Unit) + Fintype.card (Fin n ⊕ Unit) + (N - 1) ≤ 3 * g := by simp; omega
    have hf : ∀ k, (f k).IsHomogeneous (N - 1) ∧ Bounded (3 * g) (f k) := by
      rintro (j | u)
      · exact ⟨(hhom.rename_isHomogeneous).pderiv, boundedDegreeMvPolynomial_5 _ (boundedDegreeRename e hbdImpl)⟩
      · exact ⟨(hhom.rename_isHomogeneous).pderiv.neg, boundedDegree_5 (boundedDegreeMvPolynomial_5 _ (boundedDegreeRename e hbdImpl))⟩
    have hnz : ∀ y : Fin n ⊕ Unit → AlgebraicClosure ℚ, (∀ k, aeval y (f k) = 0) → y = 0 := by
      intro y hy
      have hz : ∀ i, aeval (y ∘ e) (pderiv i Φ) = 0 := by
        intro i
        rw [← aeval_rename, ← pderiv_rename he]
        rcases i with _ | j
        · simpa [f, e] using hy (.inr ())
        · exact hy (.inl j)
      have h0 := hsingImpl _ hz
      funext k
      rcases k with j | u
      · exact congrFun h0 (some j)
      · exact congrFun h0 none
    have idealSpan_48 := hRootInProof_4 (3 * g) (N - 1) (Fin n ⊕ Unit) (Fin n ⊕ Unit) f hUnivEqBy hf hnz F x'
    rw [hfP, logHeight_smul_eq_logHeight _ (neg_ne_zero.2 hx0)] at idealSpan_48
    have hAevalIdentity_13 := logHeight_comp_le φ fun I : {I : Fin n → Fin n ⊕ Unit // β ∘ I = β ∘ .inl} =>
      (Matrix.of fun s t => fieldIdentity w s (I.1 t)).det
    have hSumEqZero : ∀ b, IsWeightedHomogeneousLogHeightTheory.logHeightInProof β x' b ≤ logHeight x' := fun b => logHeight_comp_le Subtype.val x'
    have hInrMembership : ∑ s : Fin n, IsWeightedHomogeneousLogHeightTheory.logHeightInProof β x' (β (.inl s)) ≤ n * logHeight x' :=
      calc _ ≤ ∑ _s : Fin n, logHeight x' := Finset.sum_le_sum fun s _ => hSumEqZero _
        _ = n * logHeight x' := by simp
    have hsum2 : ∑ b : Unit, IsWeightedHomogeneousLogHeightTheory.logHeightInProof β x' b ≤ logHeight x' := by simpa using hSumEqZero ()
    have hh : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε0 : (0 : ℝ) ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) := by positivity
    have hε : 1 / (((2 ^ g : ℕ) : ℝ) + 1) ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ ((2 ^ g : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hLogHeightIdentity_16 : 1 / (((2 ^ g : ℕ) : ℝ) + 1) * ∑ b : Unit, IsWeightedHomogeneousLogHeightTheory.logHeightInProof β x' b ≤ logHeight x' / 2 :=
      calc _ ≤ 1 / (((2 ^ g : ℕ) : ℝ) + 1) * logHeight x' := mul_le_mul_of_nonneg_left hsum2 hε0
        _ ≤ 1 / 2 * logHeight x' := mul_le_mul_of_nonneg_right hε hh
        _ = logHeight x' / 2 := by ring
    have hNBound_4 : (n : ℝ) * logHeight x' + logHeight x' ≤ ((N - 1 : ℕ) : ℝ) * logHeight x' := by
      have : (n : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ N - 1)
      nlinarith
    have hx' : logHeight x ≤ logHeight x' := hxe ▸ logHeight_comp_le e x'
    have hmainImpl : logHeight x' ≤ (finrank ℚ F : ℝ) * (2 * sizeMvPolynomial (G (2 ^ g)) F + 2 * (G (3 * g) : ℝ)) := by
      linarith
    have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    calc logHeight x ≤ logHeight x' := hx'
      _ ≤ _ := hmainImpl
      _ ≤ finrank ℚ F * sizeMvPolynomial (G' g) F := mul_le_mul_of_nonneg_left (numberFieldNonneg hT hL g F) hd

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
