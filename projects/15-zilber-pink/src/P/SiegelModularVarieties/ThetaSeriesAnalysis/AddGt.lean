import P.SiegelModularVarieties.ThetaSeriesAnalysis.ExtFderiv
import P.SiegelModularVarieties.ThetaSeriesAnalysis.MvPolynomialPolynomial

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelOptimalBounds.DeprecatedContDiffTheory
open Finset Matrix MaxSynthPendingDepthDifferentiableTheory MaxSynthPendingDepthDifferentiableTheory.A
open scoped ContDiff Real
variable {ι : Type} {L L' : List (submoduleInProof_4 ι)} {D D' : ℕ} {f f' : submoduleExt ι}

theorem zGt (D : ℕ) (z : ℂ) : StdElimCondition L D fun _ => z := ⟨supportedMembership _, supportedMembership _⟩
theorem addMemGt {u : submoduleInProof_4 ι} (h : u ∈ W L ^ D) : StdElimCondition L D fun x => (u x : ℂ) := ⟨h, supportedMembership 0⟩
theorem addMem (h : StdElimCondition L D f) (hD : D ≤ D') : StdElimCondition L D' f := ⟨up hD h.1, up hD h.2⟩
theorem addMemNegMem (hL : ∀ u ∈ L, u ∈ L') (h : StdElimCondition L D f) : StdElimCondition L' D f := ⟨intermediateFieldGt hL h.1, intermediateFieldGt hL h.2⟩
theorem addGt_21 (h : StdElimCondition L D f) (h' : StdElimCondition L D f') : StdElimCondition L D fun x => f x + f' x := ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
theorem negMemMemOfEqOfMemGt (h : StdElimCondition L D f) : StdElimCondition L D fun x => -f x := ⟨neg_mem h.1, neg_mem h.2⟩
theorem addGtMul (h : StdElimCondition L D f) (h' : StdElimCondition L D' f') : StdElimCondition L (D + D') fun x => f x * f' x :=
  ⟨Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_re _ _) (sub_mem (A.mulMemIteratedPreimage h.1 h'.1) (A.mulMemIteratedPreimage h.2 h'.2)),
    Set.mem_of_eq_of_mem (funext fun _ => Complex.mul_im _ _) (add_mem (A.mulMemIteratedPreimage h.1 h'.2) (A.mulMemIteratedPreimage h.2 h'.1))⟩
theorem mulGt_10 (z : ℂ) (h : StdElimCondition L D f) : StdElimCondition L D fun x => z * f x := addMem (addGtMul (zGt 0 z) h) (zero_add D).le

theorem sumGt_6 {κ : Type} (s : Finset κ) {F : κ → submoduleExt ι} (h : ∀ i, StdElimCondition L D (F i)) : StdElimCondition L D fun x => ∑ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact zGt D 0
  | cons a s _ ih => simp only [sum_cons]; exact addGt_21 (h a) ih

theorem cardGtProd_5 {κ : Type} (s : Finset κ) {F : κ → submoduleExt ι} (h : ∀ i, StdElimCondition L D (F i)) :
    StdElimCondition L (s.card * D) fun x => ∏ i ∈ s, F i x := by
  induction s using cons_induction with
  | empty => exact zGt _ 1
  | cons a s _ ih => simp only [prod_cons, card_cons]; exact addMem (addGtMul (h a) ih) (by rw [add_one_mul, add_comm])

theorem addGtMul_3 {l m n : Type} [Fintype m] {P : (ι → ℝ) → Matrix l m ℂ} {Q : (ι → ℝ) → Matrix m n ℂ}
    (h : ∀ i j, StdElimCondition L D fun x => P x i j) (h' : ∀ i j, StdElimCondition L D' fun x => Q x i j) (i : l) (j : n) :
    StdElimCondition L (D + D') fun x => (P x * Q x) i j := by
  simp only [Matrix.mul_apply]
  exact sumGt_6 _ fun k => addGtMul (h i k) (h' k j)

section
variable {n : Type} [Fintype n] [DecidableEq n] {P : (ι → ℝ) → Matrix n n ℂ}

theorem cardGtDet (h : ∀ i j, StdElimCondition L D fun x => P x i j) : StdElimCondition L (Fintype.card n * D) fun x => (P x).det := by
  simp only [det_apply']
  exact sumGt_6 _ fun σ => mulGt_10 _ (cardGtProd_5 _ fun i => h _ i)

theorem cardGtAdjugate (h : ∀ i j, StdElimCondition L D fun x => P x i j) (i j : n) : StdElimCondition L (Fintype.card n * D) fun x => (P x).adjugate i j := by
  simp only [adjugate_apply]
  refine cardGtDet fun a b => ?_
  rcases eq_or_ne a j with rfl | e
  · simp only [updateRow_self]; exact zGt _ _
  · simp only [updateRow_ne e]; exact h a b
end

theorem addGtInlGt {g : ℕ} (p : ConstVarSaturationData g) : StdElimCondition (ModelSequenceOfBlowupsCondition g) 3 fun t => mvPolynomialPolynomial_3 t p :=
  addGt_21 (addMemGt (up (by norm_num) (powBoundInProof_348 (expMemSubmodule (.inl p)))))
    (addGtMul (addMemGt (intermediateFieldGt (List.subset_append_right _ (SubmoduleFinrankCondition g)) (pointSubmoduleMemPow p.1.1 p.1.2))) (zGt 0 _))

theorem expGt_19 {g : ℕ} (p : ConstVarSaturationData g) : StdElimCondition (ModelSequenceOfBlowupsCondition g) 7 fun t => Complex.exp (2 * π * Complex.I * mvPolynomialPolynomial_3 t p) := by
  simp only [mvPolynomialPolynomial_3, matrixLog, cexpEqExp_3]
  have a : StdElimCondition (ModelSequenceOfBlowupsCondition g) 1 fun t => 1 + Complex.I * (t (.inl p) : ℝ) :=
    addGt_21 (zGt 1 1) (mulGt_10 _ (addMemGt ((pow_one (W _)).ge (coneLam _))))
  have w : StdElimCondition (ModelSequenceOfBlowupsCondition g) 1 fun t => (((1 + t (.inl p) * t (.inl p))⁻¹ : ℝ) : ℂ) :=
    addMemGt (powBoundInProof_348 (w1Impl (List.mem_append_right _ (univMembership_5 (fun l (t : EncArrTopEncData g → ℝ) => (1 + t l * t l)⁻¹) (.inl p)))))
  have e : StdElimCondition (ModelSequenceOfBlowupsCondition g) 1 fun t => ((Real.exp (-(2 * π) * pointSubmodule_2 p.1.1 p.1.2 t) : ℝ) : ℂ) :=
    addMemGt (w1Impl (univMembership_5 (fun (p : ConstVarSaturationData g) t => Real.exp (-(2 * π) * pointSubmodule_2 p.1.1 p.1.2 t)) p))
  have q := addGtMul (addGtMul a a) w
  exact addGtMul (addGtMul q q) e

variable [Fintype ι]

theorem contDiffInProof (hL : ∀ f ∈ L, ContDiff ℝ ω f) (h : StdElimCondition L D f) : ContDiff ℝ ω f := contDiffInProof_5 (contDiffInProof_4 hL h.1) (contDiffInProof_4 hL h.2)

variable [DecidableEq ι]

theorem casesOnInProof (h : SubringPullCondition_3 D L) (hD : D ≤ D') : SubringPullCondition_3 D' L := fun f hf => ⟨(h f hf).1, fun j => up hD ((h f hf).2 j)⟩

theorem submoduleExt_3 (casesOnInProof_4 : SubmoduleSubmoduleExtCondition) (h : StdElimCondition L D f) (hL : SubringPullCondition_3 D' L) : ContDiffSubmoduleExtCondition f ∧ ∀ j, StdElimCondition L (D + D') (submoduleExt_4 j f) :=
  ((casesOnInProof_4 ι L D 0 f 0).2.2.1 h).2.2.2.2.2 D' hL

theorem addGt_29 (adj : OneTraceCondition) (casesOnInProof_4 : SubmoduleSubmoduleExtCondition) {c B : ℕ} (hB : 16 ≤ B) (hD : D ≤ B) (h : StdElimCondition L D f) (h0 : ∀ x, f x ≠ 0)
    (hL : SubringPullCondition_3 D L) (hK : SubmoduleCardCondition_3 L c B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (StdElimCondition L' 1 fun x => (f x)⁻¹) ∧ SubringPullCondition_3 (2 + (D + D)) L' ∧ SubmoduleCardCondition_3 L' (c + 1) B := by
  obtain ⟨L', a1, a2, a3, a4Impl⟩ := (casesOnInProof_4 ι L (2 + (D + D)) 0 0 0).2.2.2.2 Unit fun _ x => (f x)⁻¹
  have d := submoduleExt_3 casesOnInProof_4 h hL
  have smImpl : ContDiffSubmoduleExtCondition fun x => (f x)⁻¹ := fun k => (d.1 k).inv h0
  obtain ⟨B, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
  refine ⟨L', a2, a3 (), a4Impl (casesOnInProof hL (by omega)) fun _ => ⟨smImpl, fun j => ?_⟩,
    adj ι L L' c _ Unit _ (fun _ k => k.casesOn (fun _ => -1) fun k => k.casesOn f fun _ _ => 0) hB hK
      (fun u hu => (hL u hu).1) (by simp) (fun _ => smImpl) (fun _ k => ?_) (fun _ x => ?_) (fun _ => ?_) a1⟩
  · rw [show submoduleExt_4 j (fun x => (f x)⁻¹) = _ from funext fun x => fderivIdentity_40 ((d.1 1).differentiable one_ne_zero x) (h0 x)]
    exact mulGt_10 _ (addGtMul (addGtMul (a3 ()) (a3 ())) (addMemNegMem a2 (d.2 j)))
  · rcases k with _ | _ | k
    exacts [zGt _ _, addMem h hD, zGt _ _]
  · simp [sum_range_succ', h0 x]
  · exact dense_univ.mono fun x _ => by simp [sum_range_succ', h0 x]

end SiegelOptimalBounds.DeprecatedContDiffTheory
