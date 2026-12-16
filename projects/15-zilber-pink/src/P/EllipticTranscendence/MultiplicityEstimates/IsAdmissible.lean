import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.GeneralPosition
import P.EllipticTranscendence.AuxiliaryFunctionBounds.EndAddSubmonoid

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.CastAddNatAddTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.Z MvPolynomial

noncomputable section

section Basic

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

theorem derivationAddSubmonoidEq (v w : Fin 4 → ℂ) (b : addSubmonoidInProof) : Λ.natDegreeBound v (Λ.natDegreeBound w b) = Λ.natDegreeBound w (Λ.natDegreeBound v b) := by
  have h := congrArg (fun D : Derivation ℂ addSubmonoidInProof addSubmonoidInProof => D b) (MaxSynthPendingDepthAbsImLeNormTheory.mulIdentityDerivationEq Λ v w)
  simp only [Derivation.commutator_apply] at h
  exact sub_eq_zero.mp h

theorem subEqEval_2 (v w : Fin 4 → ℂ) : Λ.natDegreeBound (v - w) = Λ.natDegreeBound v - Λ.natDegreeBound w := by
  have : v - w = v + (-1 : ℂ) • w := by rw [neg_one_smul, sub_eq_add_neg]
  rw [this, Z.matrixNegRight, Z.smulSumSmulSmulEq, neg_one_smul, sub_eq_add_neg]

theorem mulIdentity_1107 (i : Fin 4) : Λ.derivationAddSubmonoid i (nodeInProof i) = 2 * eisensteinSeriesUpperHalfPlane i := by
  have h := MaxSynthPendingDepthAbsImLeNormTheory.mvPolynomialSingle_2 Λ i (Fin.castAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply, if_neg (MaxSynthPendingDepthAbsImLeNormTheory.castAddNeNatAdd_5 i i)] at h
  simpa [nodeInProof] using h

theorem polynomialIdentity_214 (i : Fin 4) :
    Λ.derivationAddSubmonoid i (eisensteinSeriesUpperHalfPlane i) = Polynomial.aeval (nodeInProof i) (Polynomial.derivative (Λ.traceEqZero i)) := by
  have h := MaxSynthPendingDepthAbsImLeNormTheory.mvPolynomialSingle_2 Λ i (Fin.natAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply,
    if_neg (fun e => MaxSynthPendingDepthAbsImLeNormTheory.castAddNeNatAdd_5 i i e.symm)] at h
  simpa [eisensteinSeriesUpperHalfPlane] using h

theorem polynomialEqZero_27 (k i : Fin 4) :
    Λ.derivationAddSubmonoid k (eisensteinSeriesUpperHalfPlane i ^ 2 - Polynomial.aeval (nodeInProof i) (Λ.traceEqZero i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval]
  by_cases h : k = i
  · subst h
    rw [mulIdentity_1107, polynomialIdentity_214]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  · rw [MaxSynthPendingDepthAbsImLeNormTheory.nodeEqZero Λ h, MaxSynthPendingDepthAbsImLeNormTheory.valueEqZero_585 Λ h]
    simp

theorem polynomialEqZero_7 (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.natDegreeBound v (eisensteinSeriesUpperHalfPlane i ^ 2 - Polynomial.aeval (nodeInProof i) (Λ.traceEqZero i)) = 0 := by
  have key : ∀ t : Finset (Fin 4),
      (∑ k ∈ t, v k • Λ.derivationAddSubmonoid k) (eisensteinSeriesUpperHalfPlane i ^ 2 - Polynomial.aeval (nodeInProof i) (Λ.traceEqZero i)) = 0 := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply, ih, polynomialEqZero_27]
      simp
  exact key Finset.univ

theorem projLeDist {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (subringMvPowerSeries_2 J) V)
    (x : Fin 4 → ℂ) : proj h x ∈ subringMvPowerSeries_2 J ∧ x - proj h x ∈ V := by
  refine ⟨by simp [proj], ?_⟩
  have := Submodule.projection_add_projection_eq_self h x
  have h2 : x - proj h x = V.projection (subringMvPowerSeries_2 J) h.symm x := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact this.symm
  rw [h2]
  simp

theorem addIdentity_596 (x la : Fin 4 → ℂ) (hla : la ∈ Λ.submoduleRatFunc) : Λ.maxLeRange (x + la) = Λ.maxLeRange x := by
  have hl : ∀ i, la i ∈ (Λ.detEqFromCols i).lattice := fun i =>
    hla i (Set.mem_univ i)
  unfold PeriodPairMatrixPrimData.maxLeRange
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.addCases_left, PeriodPairMatrixPrimData.inlEqValueNonpos, Pi.add_apply]
    rw [PeriodPair.weierstrassP_add_coe (Λ.detEqFromCols i) (x i) ⟨la i, hl i⟩]
  · simp only [Fin.addCases_right, PeriodPairMatrixPrimData.derivWeierstrassPInProof, Pi.add_apply]
    rw [PeriodPair.derivWeierstrassP_add_coe (Λ.detEqFromCols i) (x i) ⟨la i, hl i⟩]

theorem mvPolynomialEqZero_50 (wsInProof : IdealAddSubmonoidCondition_2) (p : Ideal addSubmonoidInProof) {J : Finset (Fin 4)}
    (h : IsCompl (subringMvPowerSeries_2 J) (Stab Λ p)) (z la : Fin 4 → ℂ) (hla : la ∈ Λ.submoduleRatFunc) (hz : z ∈ ZsImpl Λ p)
    (hf : LatticeCondition_5 Λ (z + proj h la)) : ∀ b ∈ p, MvPolynomial.aeval (Λ.maxLeRange (z + proj h la)) b = 0 := by
  obtain ⟨_, hvImpl⟩ := projLeDist h la
  set v := la - proj h la with hvdef
  have hl : ∀ i, la i ∈ (Λ.detEqFromCols i).lattice := fun i =>
    hla i (Set.mem_univ i)
  have e : z + proj h la = (z + -v) + la := by
    rw [hvdef]
    abel
  have hfin : LatticeCondition_5 Λ (z + -v) := by
    intro i hi
    apply hf i
    rw [e]
    exact (Λ.detEqFromCols i).lattice.add_mem hi (hl i)
  have hmem := wsInProof l Λ p z (-v) hz (Submodule.neg_mem _ hvImpl) hfin
  intro b hb
  rw [e, addIdentity_596 Λ _ _ hla]
  exact hmem.2 b hb

end Basic

section CMFieldPropertiesImpl

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

def eNNRealIdentity (ws : List (Bool × (Fin 4 → ℂ))) (b : addSubmonoidInProof) : addSubmonoidInProof :=
  ws.foldl (fun acc x => Λ.natDegreeBound x.2 acc) b

def logLeFinrank (ws : List (Bool × (Fin 4 → ℂ))) : ℕ := ws.countP (fun x => x.1)

def IsAdmissibleImpl (V W : Submodule ℂ (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) : Prop :=
  ∀ x ∈ ws, (x.1 = true → x.2 ∈ W) ∧ (x.1 = false → x.2 ∈ V)

theorem casesOnIdentity (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) (b : addSubmonoidInProof) :
    eNNRealIdentity Λ (x :: ws) b = eNNRealIdentity Λ ws (Λ.natDegreeBound x.2 b) := rfl

theorem bIdentity_5 (b : addSubmonoidInProof) : eNNRealIdentity Λ [] b = b := rfl

theorem addIdentity_819 (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) :
    logLeFinrank (x :: ws) = logLeFinrank ws + if x.1 then 1 else 0 := by
  unfold logLeFinrank
  rw [List.countP_cons]

theorem addIdentity_51 (ws : List (Bool × (Fin 4 → ℂ))) (a b : addSubmonoidInProof) :
    eNNRealIdentity Λ ws (a + b) = eNNRealIdentity Λ ws a + eNNRealIdentity Λ ws b := by
  induction ws generalizing a b with
  | nil => rfl
  | cons x ws ih => rw [casesOnIdentity, casesOnIdentity, casesOnIdentity, map_add, ih]

theorem powIdentity_11 (ws : List (Bool × (Fin 4 → ℂ))) (c : ℂ) (b : addSubmonoidInProof) :
    eNNRealIdentity Λ ws (c • b) = c • eNNRealIdentity Λ ws b := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [casesOnIdentity, casesOnIdentity, Derivation.map_smul, ih]

theorem valueEqZero_271 (ws : List (Bool × (Fin 4 → ℂ))) : eNNRealIdentity Λ ws 0 = 0 := by
  simpa using powIdentity_11 Λ ws 0 0

theorem nilConsEq_17 (ws : List (Bool × (Fin 4 → ℂ))) (v : Fin 4 → ℂ) (b : addSubmonoidInProof) :
    eNNRealIdentity Λ ws (Λ.natDegreeBound v b) = Λ.natDegreeBound v (eNNRealIdentity Λ ws b) := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [casesOnIdentity, casesOnIdentity, derivationAddSubmonoidEq, ih]

variable (p : Ideal addSubmonoidInProof) (V W : Submodule ℂ (Fin 4 → ℂ))

theorem mulMemP (ws : List (Bool × (Fin 4 → ℂ))) (hws : IsAdmissibleImpl V W ws) :
    ∀ (t : ℕ) (c b : addSubmonoidInProof), (∀ ws', IsAdmissibleImpl V W ws' → logLeFinrank ws' ≤ t → eNNRealIdentity Λ ws' b ∈ p) →
      logLeFinrank ws ≤ t → eNNRealIdentity Λ ws (c * b) ∈ p := by
  induction ws with
  | nil =>
    intro t c b hb _
    exact p.mul_mem_left c (hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _))
  | cons x ws ih =>
    intro t c b hb hc
    have hIsAdmissibleEqMemConsOfMem : IsAdmissibleImpl V W ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [addIdentity_819] at hc
    rw [casesOnIdentity, Derivation.leibniz, smul_eq_mul, smul_eq_mul, addIdentity_51]
    refine p.add_mem ?_ ?_
    · refine ih hIsAdmissibleEqMemConsOfMem (t - if x.1 then 1 else 0) c (Λ.natDegreeBound x.2 b) (fun ws' hvImpl hcnImpl => ?_) (by omega)
      rw [← casesOnIdentity]
      refine hb (x :: ws') (fun y hy => ?_) ?_
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hvImpl y hy
      · rw [addIdentity_819]
        omega
    · rw [mul_comm]
      exact ih hIsAdmissibleEqMemConsOfMem t (Λ.natDegreeBound x.2 c) b hb (by omega)

def idealAddSubmonoid_3 (t : ℕ) : Ideal addSubmonoidInProof where
  carrier := {b | ∀ ws, IsAdmissibleImpl V W ws → logLeFinrank ws ≤ t → eNNRealIdentity Λ ws b ∈ p}
  add_mem' := by
    intro a b ha hb ws hvImpl hc
    rw [addIdentity_51]
    exact p.add_mem (ha ws hvImpl hc) (hb ws hvImpl hc)
  zero_mem' := by
    intro ws _ _
    rw [valueEqZero_271]
    exact p.zero_mem
  smul_mem' := by
    intro c b hb ws hvImpl hc
    exact mulMemP Λ p V W ws hvImpl _ c b hb hc

theorem pMembership_28 {t : ℕ} {b : addSubmonoidInProof} :
    b ∈ idealAddSubmonoid_3 Λ p V W t ↔ ∀ ws, IsAdmissibleImpl V W ws → logLeFinrank ws ≤ t → eNNRealIdentity Λ ws b ∈ p := Iff.rfl

theorem bMemP_5 {t : ℕ} {b : addSubmonoidInProof} (hb : b ∈ idealAddSubmonoid_3 Λ p V W t) : b ∈ p :=
  hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _)

theorem bMembership_16 {t t' : ℕ} (httImpl : t' ≤ t) {b : addSubmonoidInProof} (hb : b ∈ idealAddSubmonoid_3 Λ p V W t) :
    b ∈ idealAddSubmonoid_3 Λ p V W t' :=
  fun ws hvImpl hc => hb ws hvImpl (hc.trans httImpl)

theorem addIdentityMemConsMem_2 {t : ℕ} {v : Fin 4 → ℂ} (hvImpl : v ∈ V) {b : addSubmonoidInProof} (hb : b ∈ idealAddSubmonoid_3 Λ p V W t) :
    Λ.natDegreeBound v b ∈ idealAddSubmonoid_3 Λ p V W t := by
  intro ws hws hc
  rw [← casesOnIdentity Λ (false, v)]
  refine hb _ (fun y hy => ?_) (by rw [addIdentity_819]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun h => absurd h (by simp), fun _ => hvImpl⟩
  · exact hws y hy

theorem addIdentityMemConsMem {t : ℕ} {w : Fin 4 → ℂ} (hw : w ∈ W) {b : addSubmonoidInProof} (hb : b ∈ idealAddSubmonoid_3 Λ p V W (t + 1)) :
    Λ.natDegreeBound w b ∈ idealAddSubmonoid_3 Λ p V W t := by
  intro ws hws hc
  rw [← casesOnIdentity Λ (true, w)]
  refine hb _ (fun y hy => ?_) (by rw [addIdentity_819]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun _ => hw, fun h => absurd h (by simp)⟩
  · exact hws y hy

end CMFieldPropertiesImpl

section wsInProof_2

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

theorem stabMembership_4 (p : Ideal addSubmonoidInProof) {J : Finset (Fin 4)} (h : IsCompl (subringMvPowerSeries_2 J) (Stab Λ p)) {t : ℕ}
    {x : Fin 4 → ℂ} (hx : x ∈ Λ.subgroupAdicCompletion.map (proj h)) {b : addSubmonoidInProof}
    (hb : b ∈ idealAddSubmonoid_3 Λ p (Stab Λ p) Λ.subgroupAdicCompletion (t + 1)) : Λ.natDegreeBound x b ∈ idealAddSubmonoid_3 Λ p (Stab Λ p) Λ.subgroupAdicCompletion t := by
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
  have e : proj h w = w - (w - proj h w) := by abel
  rw [e, subEqEval_2, Derivation.sub_apply]
  exact Submodule.sub_mem _ (addIdentityMemConsMem Λ p _ _ hw hb)
    (bMembership_16 Λ p _ _ (Nat.le_succ t) (addIdentityMemConsMem_2 Λ p _ _ (projLeDist h w).2 hb))

def submoduleAddSubmonoid (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) : Submodule ℂ addSubmonoidInProof :=
  Submodule.span ℂ {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ s ∧ b = Λ.addSubmonoidInProof_2 κ (mvPolynomialAddSubmonoid F)}

theorem wEqAdd {w : Fin 4 → ℂ} (hw : w ∈ Λ.subgroupAdicCompletion) :
    ∃ c0 c1 : ℂ, w = c0 • Λ.w1Impl + c1 • Λ.w2Impl := by
  obtain ⟨c, rfl⟩ := hw
  refine ⟨c 0, c 1, ?_⟩
  funext k
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, PeriodPairMatrixPrimData.w1Impl, PeriodPairMatrixPrimData.w2Impl,
    mul_comm]

theorem addIdentity_844 (κ : Fin 2 → ℕ) (b : addSubmonoidInProof) :
    Λ.natDegreeBound Λ.w1Impl (Λ.addSubmonoidInProof_2 κ b) = Λ.addSubmonoidInProof_2 ![κ 0 + 1, κ 1] b := by
  simp only [PeriodPairMatrixPrimData.addSubmonoidInProof_2, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [Function.iterate_succ_apply']

theorem addIdentity_1084 (κ : Fin 2 → ℕ) (b : addSubmonoidInProof) :
    Λ.natDegreeBound Λ.w2Impl (Λ.addSubmonoidInProof_2 κ b) = Λ.addSubmonoidInProof_2 ![κ 0, κ 1 + 1] b := by
  have hc : Function.Commute (Λ.natDegreeBound Λ.w2Impl) (Λ.natDegreeBound Λ.w1Impl) := fun x => derivationAddSubmonoidEq Λ _ _ x
  simp only [PeriodPairMatrixPrimData.addSubmonoidInProof_2, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [(hc.iterate_right (κ 0)) _, Function.iterate_succ_apply']

theorem addMembership_53 (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) {w : Fin 4 → ℂ} (hw : w ∈ Λ.subgroupAdicCompletion) {b : addSubmonoidInProof}
    (hb : b ∈ submoduleAddSubmonoid Λ F s) : Λ.natDegreeBound w b ∈ submoduleAddSubmonoid Λ F (s + 1) := by
  obtain ⟨c0, c1, rfl⟩ := wEqAdd Λ hw
  have hle : submoduleAddSubmonoid Λ F s ≤ (submoduleAddSubmonoid Λ F (s + 1)).comap (Λ.natDegreeBound (c0 • Λ.w1Impl + c1 • Λ.w2Impl)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    show Λ.natDegreeBound (c0 • Λ.w1Impl + c1 • Λ.w2Impl) (Λ.addSubmonoidInProof_2 κ (mvPolynomialAddSubmonoid F)) ∈ submoduleAddSubmonoid Λ F (s + 1)
    rw [Z.matrixNegRight, Z.smulSumSmulSmulEq, Z.smulSumSmulSmulEq, Derivation.add_apply, Derivation.smul_apply,
      Derivation.smul_apply, addIdentity_844, addIdentity_1084]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · exact ⟨_, by simp; omega, rfl⟩
    · exact ⟨_, by simp; omega, rfl⟩
  exact hle hb

theorem bMemP_2 (F : MvPolynomial (Fin 4) ℂ) (p : Ideal addSubmonoidInProof) {s N : ℕ} (hsN : s ≤ N)
    (hp : idealAddSubmonoid Λ F N ≤ p) {b : addSubmonoidInProof} (hb : b ∈ submoduleAddSubmonoid Λ F s) : b ∈ p := by
  have : submoduleAddSubmonoid Λ F s ≤ p.restrictScalars ℂ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    exact hp (Ideal.mem_sup_right (Ideal.subset_span ⟨κ, hκ.trans hsN, rfl⟩))
  exact this hb

theorem pMembership_31 (F : MvPolynomial (Fin 4) ℂ) (p : Ideal addSubmonoidInProof) (N : ℕ) (hp : idealAddSubmonoid Λ F N ≤ p)
    (ws : List (Bool × (Fin 4 → ℂ))) (hws : IsAdmissibleImpl (Stab Λ p) Λ.subgroupAdicCompletion ws) :
    ∀ (t s : ℕ) (b : addSubmonoidInProof), logLeFinrank ws ≤ t → b ∈ submoduleAddSubmonoid Λ F s → s + t + 1 ≤ N → eNNRealIdentity Λ ws b ∈ p := by
  induction ws with
  | nil => intro t s b _ hb hst; exact bMemP_2 Λ F p (by omega) hp hb
  | cons x ws ih =>
    intro t s b hc hb hst
    have hIsAdmissibleEqMemConsOfMem : IsAdmissibleImpl (Stab Λ p) Λ.subgroupAdicCompletion ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [addIdentity_819] at hc
    rw [casesOnIdentity]
    cases hx1 : x.1 with
    | true =>
      rw [hx1] at hc
      simp only [if_true] at hc
      exact ih hIsAdmissibleEqMemConsOfMem (t - 1) (s + 1) _ (by omega) (addMembership_53 Λ F s (hx.1 hx1) hb) (by omega)
    | false =>
      rw [hx1] at hc
      rw [nilConsEq_17]
      exact (hx.2 hx1) _ (ih hIsAdmissibleEqMemConsOfMem t s b (by simpa using hc) hb hst)

theorem mulLeStab (F : MvPolynomial (Fin 4) ℂ) (p : Ideal addSubmonoidInProof) (T' r : ℕ) (hT : 1 ≤ T')
    (hp : idealAddSubmonoid Λ F ((r + 1) * T') ≤ p) : idealAddSubmonoid Λ F (r * T') ≤ idealAddSubmonoid_3 Λ p (Stab Λ p) Λ.subgroupAdicCompletion (T' - 1) := by
  refine sup_le ?_ ?_
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩ ws _ _
    cases ws with
    | nil => exact hp (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    | cons x ws => rw [casesOnIdentity, polynomialEqZero_7, valueEqZero_271]; exact p.zero_mem
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩ ws hws hc
    refine pMembership_31 Λ F p _ hp ws hws (T' - 1) (r * T') _ hc
      (Submodule.subset_span ⟨κ, hκ, rfl⟩) ?_
    rw [add_mul, one_mul]
    omega

theorem bMemStab (p : Ideal addSubmonoidInProof) {J : Finset (Fin 4)} (h : IsCompl (subringMvPowerSeries_2 J) (Stab Λ p))
    {x : Fin 4 → ℂ} (k : ℕ) (hx : 0 < k → x ∈ Λ.subgroupAdicCompletion.map (proj h)) :
    ∀ (t : ℕ) (b : addSubmonoidInProof), k ≤ t → b ∈ idealAddSubmonoid_3 Λ p (Stab Λ p) Λ.subgroupAdicCompletion t →
      (⇑(Λ.natDegreeBound x))^[k] b ∈ idealAddSubmonoid_3 Λ p (Stab Λ p) Λ.subgroupAdicCompletion (t - k) := by
  induction k with
  | zero => intro t b _ hb; simpa using hb
  | succ k ih =>
    intro t b hk hb
    rw [Function.iterate_succ_apply']
    have h1 := ih (fun hk0Impl => hx (Nat.succ_pos k)) t b (by omega) hb
    have e : t - k = (t - (k + 1)) + 1 := by omega
    rw [e] at h1
    exact stabMembership_4 Λ p h (hx (Nat.succ_pos k)) h1

theorem bMemStab_2 (p : Ideal addSubmonoidInProof) {J : Finset (Fin 4)} (h : IsCompl (subringMvPowerSeries_2 J) (Stab Λ p)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (μ : Fin m →₀ ℕ)
    (hu : ∀ j, 0 < μ j → u j ∈ Λ.subgroupAdicCompletion.map (proj h)) (L : List (Fin m)) :
    ∀ (t : ℕ) (b : addSubmonoidInProof), (L.map μ).sum ≤ t → b ∈ idealAddSubmonoid_3 Λ p (Stab Λ p) Λ.subgroupAdicCompletion t →
      (L.foldr (fun j g => (⇑(Λ.natDegreeBound (u j)))^[μ j] ∘ g) id) b ∈
        idealAddSubmonoid_3 Λ p (Stab Λ p) Λ.subgroupAdicCompletion (t - (L.map μ).sum) := by
  induction L with
  | nil => intro t b _ hb; simpa using hb
  | cons j L ih =>
    intro t b hs hb
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    simp only [List.foldr_cons, Function.comp_apply]
    have h1 := ih t b (by omega) hb
    have h2 := bMemStab Λ p h (μ j) (hu j) _ _ (by omega) h1
    have e : t - (L.map μ).sum - μ j = t - (μ j + (L.map μ).sum) := by omega
    rwa [e] at h2

def idealMvPowerSeries_8 {m : ℕ} (w : Fin m → ℕ) (N : ℕ) : Ideal (MvPowerSeries (Fin m) ℂ) where
  carrier := {f | ∀ d, Finsupp.weight w d < N → MvPowerSeries.coeff d f = 0}
  add_mem' := by
    intro a b ha hb d hd
    rw [map_add, ha d hd, hb d hd, add_zero]
  zero_mem' := by
    intro d _
    simp
  smul_mem' := by
    intro c f hf d hd
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have : Finsupp.weight w x.2 < N := by
      refine lt_of_le_of_lt ?_ hd
      rw [← hx, map_add]
      exact Nat.le_add_left _ _
    rw [hf _ this, mul_zero]

end wsInProof_2

end

end IsogenyEstimates.TranscendenceMethod.CastAddNatAddTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.Z IsogenyEstimates.TranscendenceMethod.CastAddNatAddTheory

theorem eqZeroOrPosSig (wsInProof : IdealAddSubmonoidCondition_2) : MvPolynomialIdealCondition_8 := by
  intro l Λ F T' r p J h Γ p1 m u hp hu hΓ γ hγ f hf
  rcases Nat.eq_zero_or_pos T' with hT | hT
  · subst hT
    simp
  have hle : idealMvPowerSeries_9 Λ F (r * T') p J Γ p1 u γ ≤ idealMvPowerSeries_8 (wt (sig Λ h) T') T' := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨z, b, hz, hb, rfl⟩ d hd
    obtain ⟨la, hla, hWsInProof⟩ := hΓ γ hγ
    have hw : Finsupp.weight (wt (sig Λ h) T') d = ∑ j, d j * wt (sig Λ h) T' j := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp [smul_eq_mul]
      · intro i; simp
    have hsupp : ∀ j, 0 < d j → (j : ℕ) < sig Λ h := by
      intro j hj
      by_contra hn
      have h1 : d j * wt (sig Λ h) T' j ≤ ∑ j, d j * wt (sig Λ h) T' j :=
        Finset.single_le_sum (f := fun j => d j * wt (sig Λ h) T' j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : wt (sig Λ h) T' j = T' := by simp [wt, hn]
      rw [h2] at h1
      have : T' ≤ d j * T' := Nat.le_mul_of_pos_left T' hj
      omega
    have hsum : ((List.finRange m).map d).sum ≤ T' - 1 := by
      rw [← Fin.sum_univ_def]
      have : ∑ j, d j = ∑ j, d j * wt (sig Λ h) T' j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases Nat.eq_zero_or_pos (d j) with h0 | h0
        · simp [h0]
        · simp [wt, hsupp j h0]
      omega
    have hBMemRoots := mulLeStab Λ F p T' r hT hp hb
    have injectiveWord := bMemStab_2 Λ p h u d (fun j hj => hu j (hsupp j hj)) (List.finRange m) (T' - 1)
      b hsum hBMemRoots
    have hzeroImpl := mvPolynomialEqZero_50 Λ wsInProof p h z la hla hz.1 (by rw [hWsInProof]; exact (hz.2.2 γ hγ).1)
      _ (bMemP_5 Λ p _ _ injectiveWord)
    rw [hWsInProof] at hzeroImpl
    show (∏ j, ((d j).factorial : ℂ))⁻¹ *
      (MvPolynomial.aeval (Λ.maxLeRange (z + γ))).toRingHom (finRangeFoldr (fun j => Λ.natDegreeBound (u j)) d b) = 0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, finRangeFoldr]
    rw [hzeroImpl, mul_zero]
  exact MvPowerSeries.nat_le_weightedOrder _ (hle hf)

end IsogenyEstimates.TranscendenceMethod

