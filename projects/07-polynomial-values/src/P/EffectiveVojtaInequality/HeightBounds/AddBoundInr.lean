module
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm.Field Arithmetic.V.PairForm
open Fintype (card)

namespace PairMvPolynomialCondition_2

theorem boundedDegree {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded g p) :
    Bounded g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptionalInProof {σ R : Type} [CommRing R] {e e' : ℕ} {t : σ → R} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, boundedDegree h hb, hz⟩

theorem algOfSize {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  exceptionalInProof h hx

theorem quotOfSize {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, boundedDegree h ha, boundedDegree h hb, h0, he⟩

theorem boundedDegree_9 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : AlgebraicIndependentAlgOfSize g P T) : AlgebraicIndependentAlgOfSize g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => algOfSize h (hP.2.2.1 b), fun j => boundedDegree h (hP.2.2.2 j)⟩

section Bounds
variable {G : ℕ → ℕ}

theorem addBound_4 (hG : ValuationCondition G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

theorem powBoundInProof_6 (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun x => (Nat.le_add_right x 2).trans (addBound_4 hG x)) c _

theorem monotoneGtPow (hG : ValuationCondition G) (i : ℕ) {b b' : ℕ} (h : b ≤ b') : G^[i] b ≤ G^[i] b' :=
  hG.1.iterate i h

theorem powBoundInProof_4 (hG : ValuationCondition G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem addLeMax_3 (hG : ValuationCondition G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set c := G^[i] b
  have hc : c * c + 2 * c ≤ G c := by
    have h2 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 c
    nlinarith
  exact ⟨by nlinarith, by nlinarith [Nat.mul_le_mul hx hy]⟩

end Bounds

section Points
variable {K F : Type} [Field K] [Field F]

theorem pointEq (z : PointImpl K F) {a : K} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ :=
  by
  simp [PointImpl.val, h]

theorem algebraMapInProof_2 (z : PointImpl K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [pointEq z ha, pointEq z hb, pointEq z (z.A.mul_mem ha hb), ← map_mul]
  rfl

theorem mvPolynomialIdentity_16 {ι : Type} (z : PointImpl K F) (w : ι → K) (hw : ∀ l, w l ∈ z.A) (p : MvPolynomial ι ℤ) :
    aeval w p ∈ z.A ∧ z.val (aeval w p) = aeval (fun l => z.val (w l)) p := by
  set w' : ι → z.A := fun l => ⟨w l, hw l⟩
  have h1 : aeval w p = (aeval w' p : z.A) :=
    (MvPolynomial.comp_aeval_apply w' z.A.subtype.toIntAlgHom p).symm
  have h2 : z.φ (aeval w' p) = aeval (fun l => z.val (w l)) p := by
    rw [show z.φ (aeval w' p) = z.φ.toIntAlgHom (aeval w' p) from rfl, MvPolynomial.comp_aeval_apply w' z.φ.toIntAlgHom p]
    congr 2
    funext l
    exact (pointEq z (hw l)).symm
  refine ⟨h1 ▸ (aeval w' p).2, ?_⟩
  rw [h1, pointEq z (aeval w' p).2]
  exact h2

end Points

theorem logHeightBound_4 {F ι : Type} [Field F] [AdmissibleAbsValues F] [Finite ι] {v w : ι → F}
    (hw : w ≠ 0) (hvw : ∀ i j, v i * w j = v j * w i) : logHeight v ≤ logHeight w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
  have hi : w i₀ ≠ 0 := hi₀
  have hvImpl : v = (v i₀ / w i₀) • w := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← hvw i i₀, mul_div_assoc, div_self hi, mul_one]
  by_cases hc : v i₀ / w i₀ = 0
  · rw [hvImpl, hc, zero_smul, logHeight_zero]
    exact logHeight_nonneg w
  · rw [hvImpl, logHeight_smul_eq_logHeight w hc]

theorem logNonneg (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem sqrtBound_3 {m k g g₁ R : ℕ} {hp hf H S FS d L E C : ℝ} (hd : 1 ≤ d) (hH : 0 ≤ H) (hL : 0 ≤ L) (hR : 0 < R)
    (hE : 0 ≤ E) (hpf : hp ≤ hf) (hsum : hf ≤ k * H + FS + m * S + (m + 2) * d * Real.log R)
    (flatAlgebraMap : FS ≤ m * ((1 / (g₁ + 1) : ℝ) * H + E * (1 + L))) (hm : m * (g + 1) ≤ g₁ + 1)
    (hC : m * E + (m + 2) * R ≤ C) :
    hp / d ≤ m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L) := by
  have hd0Impl : 0 < d := by linarith
  have hm' : (m : ℝ) * (g + 1) ≤ g₁ + 1 := by exact_mod_cast hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hg₁ : (0 : ℝ) < g₁ + 1 := by positivity
  have h1 : (m : ℝ) * ((1 / (g₁ + 1) : ℝ) * H) ≤ (1 / (g + 1) : ℝ) * H := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hH
    rw [mul_one_div, div_le_div_iff₀ hg₁ hg, one_mul]
    exact hm'
  have differentiableOnEqExp : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h2 : (m : ℝ) * (E * (1 + L)) + (m + 2) * d * Real.log R ≤ C * (1 + L) * d := by
    have hA : (m : ℝ) * (E * (1 + L)) ≤ m * E * (1 + L) * d := by
      have : 0 ≤ (m : ℝ) * E * (1 + L) := by positivity
      nlinarith
    have hB : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * R * (1 + L) * d := by
      have hR0Impl : (0 : ℝ) ≤ R := by positivity
      have : (m + 2 : ℝ) * d * Real.log R ≤ (m + 2) * d * R :=
        mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ m + 2) hR0Impl) (mul_nonneg hL hd0Impl.le)]
    have hC' : ((m : ℝ) * E + (m + 2) * R) * (1 + L) * d ≤ C * (1 + L) * d := by
      apply mul_le_mul_of_nonneg_right _ hd0Impl.le
      exact mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith
  rw [div_le_iff₀ hd0Impl]
  have e1 : (m * (S / d) + (k + 1 / (g + 1) : ℝ) * (H / d) + C * (1 + L)) * d =
      m * S + k * H + (1 / (g + 1) : ℝ) * H + C * (1 + L) * d := by
    field_simp
    ring
  rw [e1]
  nlinarith

section Bounds
variable {G G' : ℕ → ℕ}

theorem addBound_60 (hL : Lift G G') (g : ℕ) :
    G (G g) ≤ G' g ∧ G (G (G g + G (G g))) ≤ G' g ∧
      (∀ m R totalDegreeIffEval, m ≤ g → R ≤ G g → m * G (G g + totalDegreeIffEval) + (m + 2) * R ≤ G' (g + totalDegreeIffEval)) ∧
      ∀ m, m ≤ g → m * (g + 1) ≤ G g + 1 := by
  have hG := hL.1
  have top : ∀ i b, i ≤ 99 → G^[i] b ≤ G' b := fun i b hi => (powBoundInProof_6 hG hi b).trans (hL.2 b)
  refine ⟨top 2 g (by norm_num), ?_, ?_, ?_⟩
  · have h1 : G g ≤ G^[2] g := powBoundInProof_6 hG (i := 1) (j := 2) (by norm_num) g
    have h2 : G g + G (G g) ≤ G^[3] g := (addLeMax_3 hG h1 le_rfl).1
    exact (powBoundInProof_4 hG (powBoundInProof_4 hG h2)).trans (top 5 g (by norm_num))
  · intro m R totalDegreeIffEval hm hR
    set b := g + totalDegreeIffEval
    have hg : g ≤ G^[0] b := Nat.le_add_right g totalDegreeIffEval
    have hdn : totalDegreeIffEval ≤ G^[1] b := (Nat.le_add_left totalDegreeIffEval g).trans (powBoundInProof_6 hG (Nat.zero_le 1) b)
    have hFInProof : G g ≤ G^[1] b := powBoundInProof_4 hG hg
    have h2 : G g + totalDegreeIffEval ≤ G^[2] b := (addLeMax_3 hG hFInProof hdn).1
    have h3 : G (G g + totalDegreeIffEval) ≤ G^[3] b := powBoundInProof_4 hG h2
    have hMBound : m ≤ G^[3] b := (hm.trans hg).trans (powBoundInProof_6 hG (Nat.zero_le 3) b)
    have h4 : m * G (G g + totalDegreeIffEval) ≤ G^[4] b := (addLeMax_3 hG hMBound h3).2
    have hm2Impl : m + 2 ≤ G^[1] b := (Nat.add_le_add_right (hm.trans hg) 2).trans (addBound_4 hG b)
    have h5 : (m + 2) * R ≤ G^[4] b :=
      (addLeMax_3 hG hm2Impl (hR.trans hFInProof)).2.trans (powBoundInProof_6 hG (by norm_num) b)
    exact (addLeMax_3 hG h4 h5).1.trans (top 5 b (by norm_num))
  · intro m hm
    have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have := hG.2 g
    nlinarith

end Bounds

theorem logHeightBound_14 {G' : ℕ → ℕ} (boundsInProof : PairNumberFieldCondition) {g : ℕ} {P : Pair} {m k N : ℕ}
    {f : Fin N → P.K} {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i)) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F)
    (hy : Specialises P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.heightOneSpectrumValuation y + (k + 1 / (g + 1) : ℝ) *
      (logHeight y / finrank ℚ F) + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  have hzeroImpl : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [hzeroImpl, logHeight_zero, zero_div]
  have := (boundsInProof P F y).2.1
  have := logHeight_nonneg y
  have := logNonneg F
  positivity

end PairMvPolynomialCondition_2

open PairMvPolynomialCondition_2 in
theorem addBoundInr : LiftDualConditionCondition := by
  classical
  intro hclosedInProof boundsInProof G G' hL logHeightInProof_12 typCondition_2 submonoidCondition_6 posLogInProof_3 g P T m k N f 𝒞 p q finrankInProof_22 logHeightInProof_8 hCB _ hpq F _ _ y hy
  have hG := hL.1
  obtain ⟨hb1, hb2, coeffInProof_53, realInProof_35⟩ := addBound_60 hL g
  by_cases hf : f = 0
  · exact Or.inr (logHeightBound_14 boundsInProof hf hpq F y hy)
  obtain ⟨n, R, u, comapBound_17, hnR, hBounds_2, hBounds_3, hR, hu, hJImpl, hBounds⟩ := submonoidCondition_6 g P T m k N f 𝒞 hf logHeightInProof_8 finrankInProof_22 hCB
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (addBound_4 hG g)
  obtain ⟨hBoundedDegree_2, hBoundedDegree_3, hLeAddLeftGtMemUnionRight⟩ := posLogInProof_3 (G g) P T (Fin n) u (boundedDegree_9 hg₁ logHeightInProof_8) finrankInProof_22
    (by rw [Fintype.card_fin]; omega) (fun β i => quotOfSize hg₁ (hu β i)) hJImpl
  let E : FieldCharZeroCharZeroQuotData := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := logHeightInProof_8.2.1 }
  have liftInProof_38 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (addBound_4 hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (logHeightInProof_8.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := logHeightInProof_8.1; have := addBound_4 hG g; omega
  have finInfLeD : E.FamImpl (G g + G (G g)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => algOfSize (by omega) (logHeightInProof_8.2.2.1 l)⟩
  have naturalInProof_44 : FormsNcardCondition (G g + G (G g)) E.y (comapBound_17 ∪ hBoundedDegree_2) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hBounds_2.1 hBoundedDegree_3.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact algOfSize (by omega) (hBounds_2.2 a ha)
    · exact algOfSize (by omega) (hBoundedDegree_3.2 a ha)
  obtain ⟨h, hCardEqBy_2, listHeightLog, hBounds_4⟩ := typCondition_2 E _ (Fin (P.M + 1)) P.x (comapBound_17 ∪ hBoundedDegree_2) finInfLeD P.hIntermediateFieldEqTop naturalInProof_44
  by_cases hyh : aeval y h = 0
  · obtain ⟨H, hH0, independentInProof_2, cardFinset⟩ := logHeightInProof_12.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g))) (Fin (P.M + 1)) P.x T h rfl
      (fun l => algOfSize ((hg₁.trans liftInProof_38).trans ((Nat.le_add_left _ _).trans
        ((Nat.le_add_right _ 2).trans (addBound_4 hG _)))) (logHeightInProof_8.2.2.1 l)) hCardEqBy_2 listHeightLog
    exact Or.inl ⟨H, hH0, boundedDegree hb2 independentInProof_2, cardFinset F y hy hyh⟩
  obtain ⟨z, hHbmax, hzx⟩ := hBounds_4 F y hy hyh
  have hvalImpl : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases hLeAddLeftGtMemUnionRight F z (fun a ha => hHbmax a (Finset.mem_union_right _ ha)) with hE | flatAlgebraMap
  · refine Or.inl (exceptionalInProof hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, hJz, hDistLeO, hgzImpl, valuationSubringInProof_10, finitePlace_19, hlowerEq⟩ := hBounds F z (fun a ha => hHbmax a (Finset.mem_union_left _ ha))
  rw [hvalImpl] at hlowerEq hgzImpl
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := hclosedInProof F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ valuationSubringInProof_10 finitePlace_19 hR hfz hy0 hJz hDistLeO
    ((boundsInProof P F y).2.2 hgzImpl) hlowerEq
  have hmem : ∀ i, f i ∈ z.A := fun i => hHbmax _ (Finset.mem_union_left _ (hBounds_3 i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine logHeightBound_4 hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hpq i, ← hpq j]
      ring
    have hi := mvPolynomialIdentity_16 z P.x hxA (p i)
    have hj := mvPolynomialIdentity_16 z P.x hxA (p j)
    rw [hvalImpl] at hi hj
    rw [← hi.2, ← hj.2, ← algebraMapInProof_2 z hi.1 (hmem j), ← algebraMapInProof_2 z hj.1 (hmem i), hK]
  have hSumGtMatrixDet : ∑ l : Fin m, infinitePlaceMult (fun a => z.val (P.matrixDet (u a))) (fun a i => z.val (u a i)) (valuationSubringInProof_10 l)
      (finitePlace_19 l) ≤ m * ((1 / (G g + 1) : ℝ) * logHeight y +
        (G (G g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _ fun l _ => flatAlgebraMap (valuationSubringInProof_10 l) (finitePlace_19 l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hvalImpl] at this
    exact_mod_cast this
  rw [(boundsInProof P F y).1]
  exact sqrtBound_3 (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) (logNonneg F) hR
    (by positivity) hpf hS hSumGtMatrixDet (by exact_mod_cast realInProof_35 m (by have := hCB.1; omega))
    (by exact_mod_cast coeffInProof_53 m R _ (by have := hCB.1; omega) (by omega))
end Arithmetic.V.EffectiveForm.HeightBounds
