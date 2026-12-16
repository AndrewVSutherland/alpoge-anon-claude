import P.TranscendenceValuations.ProjectiveEndomorphisms.BindAssociated
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace ProjectiveDynamics.SubgroupZModCondition
open MvPolynomial FunctionFieldHeights
open ProjectiveDynamics.L (submoduleMatrix_2 IsAlgebraicInlIdentityCondition natDegreeNeEval mNePolynomial EvalAddSubmonoidCondition)
section
variable (κ : Type) [Field κ]
def SubringPrimeCondition_5 : Prop := ∀ N (f : FunctionFieldHeights.EncPrimrecCondition κ N) (p : addSubmonoidInProof κ N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def ElimIsHomogeneousCondition : Prop := (∀ A B : addSubmonoidInProof κ 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → κ, n ≠ 0 → Prime (natDegreeNeEval n) ∧ ∀ A : addSubmonoidInProof κ 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (natDegreeNeEval n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : κ, eval (a • p + b • s) A = 0) → natDegreeNeEval n ∣ A
def TotalDegreeIdealCondition : Prop := ∀ (A B D u : addSubmonoidInProof κ 2) (n : ℕ), SubfieldWittVectorCondition A → SubfieldWittVectorCondition B → SubfieldWittVectorCondition D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → EvalAddSubmonoidCondition A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def SubringPrimeCondition_3 : Prop := ElimIsHomogeneousCondition κ → TotalDegreeIdealCondition κ
def CharZeroMvPolynomialCondition_3 : Prop := ∀ N (f : FunctionFieldHeights.EncPrimrecCondition κ N), 2 ≤ f.d → (∀ q, Prime q → submoduleMatrix_2 f q → q ^ (f.d - 1) ∣ f.arithmeticEqMvPolynomial) ∧
  (∀ q l n, submoduleMatrix_2 (f.pow l) q → submoduleMatrix_2 (f.pow (l * n)) q) ∧
  ∀ s : Finset (addSubmonoidInProof κ N), (∀ q ∈ s, IsAlgebraicInlIdentityCondition f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def SubringSubmoduleMatrixCondition : Prop := SubringPrimeCondition_5 κ → CharZeroMvPolynomialCondition_3 κ
def MvPolynomialTotalDegreeCondition_3 : Prop := ∀ q : addSubmonoidInProof κ 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → κ, v ≠ 0 ∧ n ≠ 0 ∧ natDegreeNeEval n ∣ mNePolynomial v q ∧
  EvalAddSubmonoidCondition (natDegreeNeEval n) (mNePolynomial w q) q
def SubringPrimeCondition_4 : Prop := ElimIsHomogeneousCondition κ → MvPolynomialTotalDegreeCondition_3 κ
def SubringPrimeCondition_6 : Prop := ∀ (f : FunctionFieldHeights.EncPrimrecCondition κ 2) (q : addSubmonoidInProof κ 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ submoduleMatrix_2 f q
def PolynomialMvPolynomialCondition_31 : Prop := SubringPrimeCondition_5 κ → ElimIsHomogeneousCondition κ → TotalDegreeIdealCondition κ → CharZeroMvPolynomialCondition_3 κ → MvPolynomialTotalDegreeCondition_3 κ → SubringPrimeCondition_6 κ
end
variable {κ : Type} [Field κ] [IsAlgClosed κ] [CharZero κ]

theorem primeIff_4 {R S : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing S] [IsDomain S] [UniqueFactorizationMonoid S] (φ : R →+* S)
    (hinj : Function.Injective φ) (hint : φ.IsIntegral) (p : S) (hp : Prime p) :
    ∃ q : R, Prime q ∧ ∀ a, p ∣ φ a ↔ q ∣ a := by
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral R S := ⟨fun x => hint x⟩
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hinj
  have hP : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  set P : Ideal S := Ideal.span {p} with hPdef
  set Q : Ideal R := P.under R with hQEqAdd
  have hQ : Q.IsPrime := Ideal.IsPrime.under R P
  have hQne : Q ≠ ⊥ := Ideal.under_ne_bot_of_integral_mem hp.ne_zero
    (Ideal.mem_span_singleton_self p) (Algebra.IsIntegral.isIntegral p)
  obtain ⟨q, hqQ, hq⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hQ hQne
  have hQ' : (Ideal.span {q}).IsPrime := (Ideal.span_singleton_prime hq.ne_zero).2 hq
  have : P.LiesOver Q := ⟨rfl⟩
  have hle : Ideal.span {q} ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 hqQ
  obtain ⟨P', hHP_8, hP', hIsLocalRingEqBy⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Ideal.span {q}) P hle
  have hIdealEqUnder : Ideal.span {q} = P'.under R := hIsLocalRingEqBy.over
  have hBotDistinct_7 : P' ≠ ⊥ := by
    intro h
    have hmem : q ∈ P'.under R := hIdealEqUnder ▸ Ideal.mem_span_singleton_self q
    rw [h] at hmem
    have : algebraMap R S q = 0 := by simpa [Ideal.mem_comap] using hmem
    exact hq.ne_zero (hinj (by simpa [RingHom.algebraMap_toAlgebra] using this))
  obtain ⟨r, hIdealIsPrime_3, hr⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hP' hBotDistinct_7
  have hpr : p ∣ r := Ideal.mem_span_singleton.1 (hHP_8 hIdealIsPrime_3)
  obtain ⟨c, hc⟩ := hp.irreducible.dvd_symm hr.irreducible hpr
  have hMulMemRightIdentity : p ∈ P' := by rw [hc]; exact P'.mul_mem_right c hIdealIsPrime_3
  have hPeq : P' = P := le_antisymm hHP_8 ((Ideal.span_singleton_le_iff_mem _).2 hMulMemRightIdentity)
  have hQeq : Q = Ideal.span {q} := by rw [hIdealEqUnder, hPeq]
  refine ⟨q, hq, fun a => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton, ← hQeq]
  show φ a ∈ P ↔ a ∈ P.comap (algebraMap R S)
  rfl

theorem isRelPrimeBind : SubringPrimeCondition_5 κ := by
  intro N f p hp
  exact primeIff_4 f.pull.toRingHom f.injectivePull f.pullToRingHom p hp
theorem qMemRadical {N : ℕ} (I : Ideal (addSubmonoidInProof κ N)) (q : addSubmonoidInProof κ N)
    (h : ∀ y, (∀ p ∈ I, eval y p = 0) → eval y q = 0) : q ∈ I.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := κ)]
  intro y hy
  simp only [mem_zeroLocus_iff, coe_aeval_eq_eval] at hy
  simpa [coe_aeval_eq_eval] using h y hy

theorem isRelPrimeInProof_5 (A B : addSubmonoidInProof κ 1) (h : ∀ y, eval y A = 0 → eval y B = 0 → y = 0) :
    IsRelPrime A B := by
  have hx : ∀ i : Fin 2, ∃ m : ℕ, (X i : addSubmonoidInProof κ 1) ^ m ∈ Ideal.span {A, B} := by
    intro i
    refine qMemRadical (Ideal.span {A, B}) (X i) (fun y hy => ?_)
    have h0 := h y (hy A (Ideal.subset_span (by simp))) (hy B (Ideal.subset_span (by simp)))
    simp [h0]
  obtain ⟨m0, h0⟩ := hx 0
  obtain ⟨m1, h1⟩ := hx 1
  have hr : IsRelPrime ((X 0 : addSubmonoidInProof κ 1) ^ m0) ((X 1 : addSubmonoidInProof κ 1) ^ m1) := by
    apply IsRelPrime.pow
    rw [(X_prime (i := (0 : Fin 2)) (R := κ)).irreducible.isRelPrime_iff_not_dvd]
    rintro ⟨c, hc⟩
    have := congrArg (eval ![0, 1]) hc
    simp at this
  intro d hA hB
  have hd : ∀ x ∈ Ideal.span {A, B}, d ∣ x := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hx
    exact dvd_add (dvd_mul_of_dvd_right hA a) (dvd_mul_of_dvd_right hB b)
  exact hr (hd _ h0) (hd _ h1)

theorem zNeEval (B : addSubmonoidInProof κ 1) (h0 : eval 0 B = 0) : ∃ z, z ≠ 0 ∧ eval z B = 0 := by
  by_contra hNeInProof
  have hr := isRelPrimeInProof_5 B B (fun y hy _ => by
    by_contra hy0
    exact hNeInProof ⟨y, hy0, hy⟩)
  have hu : IsUnit B := hr dvd_rfl dvd_rfl
  have := hu.map (eval (0 : Fin 2 → κ))
  rw [h0] at this
  exact not_isUnit_zero this

theorem primeInProof_30 {N : ℕ} (n : Fin (N + 1) → κ) (hn : n ≠ 0) : Prime (natDegreeNeEval n) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  set r : addSubmonoidInProof κ N := ∑ i, C (if i = j then 0 else n i) * X i with hr
  have hl : natDegreeNeEval n = C (n j) * X j + r := by
    have : ∀ i, C (n i) * X i - C (if i = j then 0 else n i) * X i =
        if i = j then C (n j) * (X j : addSubmonoidInProof κ N) else 0 := by
      intro i; split_ifs with h <;> simp [h]
    rw [← sub_eq_iff_eq_add]
    simp only [natDegreeNeEval, r, ← Finset.sum_sub_distrib, this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let ψ : addSubmonoidInProof κ N →ₐ[κ] addSubmonoidInProof κ N := aeval (fun i => if i = j then C (n j) * X j + r else X i)
  let φ : addSubmonoidInProof κ N →ₐ[κ] addSubmonoidInProof κ N := aeval (fun i => if i = j then C (n j)⁻¹ * (X j - r) else X i)
  have hRenameIdentity_3 : ψ r = r := by
    simp only [ψ, r, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h <;> simp [h]
  have huvInProof : φ r = r := by
    simp only [φ, r, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h <;> simp [h]
  have hinv : C (n j)⁻¹ * C (n j) = (1 : addSubmonoidInProof κ N) := by rw [← C_mul, inv_mul_cancel₀ hj, C_1]
  have h1 : ψ.comp φ = AlgHom.id κ (addSubmonoidInProof κ N) := by
    apply algHom_ext; intro i
    by_cases h : i = j
    · subst h
      have e1 : φ (X i) = C (n i)⁻¹ * (X i - r) := by simp [φ]
      have e2 : ψ (X i) = C (n i) * X i + r := by simp [ψ]
      rw [AlgHom.comp_apply, e1, map_mul, map_sub, e2, hRenameIdentity_3, AlgHom.id_apply]
      have : ψ (C (n i)⁻¹) = C (n i)⁻¹ := by simp [ψ]
      rw [this, add_sub_cancel_right, ← mul_assoc, hinv, one_mul]
    · simp [φ, ψ, h]
  have h2 : φ.comp ψ = AlgHom.id κ (addSubmonoidInProof κ N) := by
    apply algHom_ext; intro i
    by_cases h : i = j
    · subst h
      have e1 : φ (X i) = C (n i)⁻¹ * (X i - r) := by simp [φ]
      have e2 : ψ (X i) = C (n i) * X i + r := by simp [ψ]
      rw [AlgHom.comp_apply, e2, map_add, map_mul, e1, huvInProof, AlgHom.id_apply]
      have : φ (C (n i)) = C (n i) := by simp [φ]
      rw [this, ← mul_assoc, mul_comm (C (n i)) (C (n i)⁻¹), hinv, one_mul, sub_add_cancel]
    · simp [φ, ψ, h]
  let e : addSubmonoidInProof κ N ≃ₐ[κ] addSubmonoidInProof κ N := AlgEquiv.ofAlgHom ψ φ h1 h2
  have he : e (X j) = natDegreeNeEval n := by
    rw [hl]; simp [e, ψ]
  rw [← he]
  exact (MulEquiv.prime_iff (e : addSubmonoidInProof κ N ≃* addSubmonoidInProof κ N)).mpr X_prime

theorem aevalNeIdeal : ElimIsHomogeneousCondition κ := by
  refine ⟨isRelPrimeInProof_5, fun n hn => ⟨primeInProof_30 n hn, fun A => ⟨?_, ?_⟩⟩⟩
  · intro hA0Impl
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    let x0 : addSubmonoidInProof κ 1 := C (n j)⁻¹ * -(∑ t : Fin 2, C (n (j.succAbove t)) * X t)
    let g : Fin 3 → addSubmonoidInProof κ 1 := Fin.insertNth j x0 (fun t => X t)
    have hb : ∀ z, eval z (bind₁ g A) = eval (fun i => eval z (g i)) A := fun z => by
      simpa [coe_aeval_eq_eval] using aeval_bind₁ z g A
    have hg : ∀ z : Fin 2 → κ, (fun i => eval z (g i)) = Fin.insertNth j (eval z x0) z := by
      intro z; funext i
      refine Fin.succAboveCases j ?_ ?_ i <;> simp [g]
    have hl : ∀ z, eval (Fin.insertNth j (eval z x0) z) (natDegreeNeEval n) = 0 := by
      intro z
      simp only [natDegreeNeEval, map_sum, map_mul, eval_C, eval_X]
      rw [Fin.sum_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, x0, map_mul, map_neg,
        map_sum, eval_C, eval_X]
      rw [← mul_assoc, mul_inv_cancel₀ hj, one_mul, neg_add_cancel]
    have hPowerSeriesDistinct_3 : eval (0 : Fin 2 → κ) x0 = 0 := by simp [x0]
    obtain ⟨z, hz, hunitInProof_5⟩ := zNeEval (bind₁ g A) (by
      rw [hb, hg, hPowerSeriesDistinct_3]
      have : Fin.insertNth (α := fun _ => κ) j 0 0 = 0 := by
        funext i; refine Fin.succAboveCases j ?_ ?_ i <;> simp
      rw [this, hA0Impl])
    refine ⟨Fin.insertNth j (eval z x0) z, ?_, hl z, ?_⟩
    · intro h; apply hz; funext t
      have := congrFun h (j.succAbove t)
      simpa using this
    · rw [← hg, ← hb, hunitInProof_5]
  · intro p s hn' hA
    subst hn'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    have hprime := primeInProof_30 _ hn
    have hI : (Ideal.span {natDegreeNeEval (crossProduct p s)}).IsPrime :=
      (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
    have hmem : A ∈ (Ideal.span {natDegreeNeEval (crossProduct p s)}).radical := by
      refine qMemRadical _ A (fun y hy => ?_)
      have hy0 : eval y (natDegreeNeEval (crossProduct p s)) = 0 := hy _ (Ideal.subset_span rfl)
      simp [natDegreeNeEval, Fin.sum_univ_succ, cross_apply] at hy0
      have hc : ∀ i, (crossProduct p s) j * y i =
          (crossProduct y s) j * p i + (crossProduct p y) j * s i := by
        intro i
        simp only [cross_apply]
        fin_cases i <;> fin_cases j <;> simp <;>
          first | linear_combination hy0 | linear_combination -hy0 | ring
      have key : y = ((crossProduct p s j)⁻¹ * (crossProduct y s) j) • p +
          ((crossProduct p s j)⁻¹ * (crossProduct p y) j) • s := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_assoc, mul_assoc, ← mul_add, ← hc i, ← mul_assoc, inv_mul_cancel₀ hj, one_mul]
      rw [key]
      exact hA _ _
    rw [hI.radical] at hmem
    exact Ideal.mem_span_singleton.mp hmem
theorem powMemIdeal_8 (A B D : addSubmonoidInProof κ 2) (h : EvalAddSubmonoidCondition A B D) (p : addSubmonoidInProof κ 2) (hp : eval 0 p = 0) :
    ∃ m, p ^ m ∈ Ideal.span {A, B, D} := by
  have : p ∈ (Ideal.span {A, B, D}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := κ)]
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have hA := hx A (Ideal.subset_span (by simp))
    have hB := hx B (Ideal.subset_span (by simp))
    have hD := hx D (Ideal.subset_span (by simp))
    have e : ∀ q : addSubmonoidInProof κ 2, aeval x q = eval x q := fun q => rfl
    rw [e] at hA hB hD ⊢
    rw [h x hA hB hD, hp]
  exact this

theorem evalEqZero_153 {σ : Type} (A : MvPolynomial σ κ) (hA : SubfieldWittVectorCondition A) (h : 0 < A.totalDegree) :
    eval 0 A = 0 := by
  rw [eval_zero, constantCoeff_eq]
  exact hA.2.coeff_eq_zero (d := 0) (by simp; omega)

theorem evalIdentity_449 (A B D : addSubmonoidInProof κ 2) (hA : A.IsHomogeneous A.totalDegree) (hB : B.IsHomogeneous B.totalDegree)
    (hD : D.IsHomogeneous D.totalDegree) (ha : 0 < A.totalDegree) (hb : 0 < B.totalDegree)
    (hd : 0 < D.totalDegree) (h : EvalAddSubmonoidCondition A B D) :
    {y : Fin 3 → κ | eval y A = 0 ∧ eval y B = 0 ∧ eval y D = 1}.Finite := by
  let f : FunctionFieldHeights.EncPrimrecCondition κ 2 :=
    { F := ![A ^ (B.totalDegree * D.totalDegree), B ^ (A.totalDegree * D.totalDegree),
        D ^ (A.totalDegree * B.totalDegree)]
      d := A.totalDegree * B.totalDegree * D.totalDegree
      d_pos := by positivity
      hom := by
        intro i
        fin_cases i
        · show (A ^ (B.totalDegree * D.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            A.totalDegree * (B.totalDegree * D.totalDegree) by ring]
          exact hA.pow _
        · show (B ^ (A.totalDegree * D.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            B.totalDegree * (A.totalDegree * D.totalDegree) by ring]
          exact hB.pow _
        · show (D ^ (A.totalDegree * B.totalDegree)).IsHomogeneous _
          rw [show A.totalDegree * B.totalDegree * D.totalDegree =
            D.totalDegree * (A.totalDegree * B.totalDegree) by ring]
          exact hD.pow _
      hYEqZero := by
        intro y hy
        have h0 := hy 0
        have h1 := hy 1
        have h2 := hy 2
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, map_pow,
          Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
        exact h y (pow_eq_zero_iff (by positivity) |>.1 h0) (pow_eq_zero_iff (by positivity) |>.1 h1)
          (pow_eq_zero_iff (by positivity) |>.1 h2) }
  have key : ∀ i : Fin 3, ∃ q : Polynomial κ, q ≠ 0 ∧
      ∀ y ∈ {y : Fin 3 → κ | eval y A = 0 ∧ eval y B = 0 ∧ eval y D = 1}, q.IsRoot (y i) := by
    intro i
    obtain ⟨p, hpmImpl, hp⟩ := f.pullToRingHom (X i)
    refine ⟨p.map (eval ![0, 0, 1]), (hpmImpl.map _).ne_zero, ?_⟩
    intro y hy
    have hc : (eval y).comp f.pull.toRingHom = eval ![0, 0, 1] := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [FunctionFieldHeights.EncPrimrecCondition.pull]
      · intro j
        fin_cases j <;>
          simp [FunctionFieldHeights.EncPrimrecCondition.pull, f, hy.1, hy.2.1, hy.2.2, zero_pow (Nat.mul_pos hb hd).ne',
            zero_pow (Nat.mul_pos ha hd).ne']
    have := congrArg (eval y) hp
    rw [Polynomial.hom_eval₂, map_zero, hc] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    simpa using this
  choose q hq0Impl hq using key
  refine (Set.Finite.pi' (t := fun i => {z | (q i).IsRoot z})
    fun i => Polynomial.finite_setOfPred_isRoot (hq0Impl i)).subset ?_
  intro y hy i
  exact hq i y hy


theorem addSubmonoidEqQ (c0 c1 : κ) (q : addSubmonoidInProof κ 1) :
    bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → addSubmonoidInProof κ 1) (bind₁ (![X 0, X 1] : Fin 2 → addSubmonoidInProof κ 2) q) = q := by
  rw [bind₁_bind₁]
  have e : (fun i => bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → addSubmonoidInProof κ 1) ((![X 0, X 1] : Fin 2 → addSubmonoidInProof κ 2) i))
      = X := by
    funext i
    fin_cases i <;> simp
  rw [e, bind₁_X_left]
  rfl

theorem bindAddSubmonoid (c0 c1 : κ) (x : addSubmonoidInProof κ 2) :
    X 2 + C c0 * X 0 + C c1 * X 1 ∣ x - bind₁ (![X 0, X 1] : Fin 2 → addSubmonoidInProof κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → addSubmonoidInProof κ 1) x) := by
  induction x using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, show p + q - (_ + _) = (p - bind₁ (![X 0, X 1] : Fin 2 → addSubmonoidInProof κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → addSubmonoidInProof κ 1) p)) + (q - bind₁ (![X 0, X 1] : Fin 2 → addSubmonoidInProof κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → addSubmonoidInProof κ 1) q)) by ring]
    exact dvd_add hp hq
  | mul_X p n hp =>
    have hn : X 2 + C c0 * X 0 + C c1 * X 1 ∣ X n - bind₁ (![X 0, X 1] : Fin 2 → addSubmonoidInProof κ 2)
        (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → addSubmonoidInProof κ 1) (X n)) := by
      fin_cases n
      · simp
      · simp
      · simp only [bind₁_X_right]
        refine ⟨1, ?_⟩
        simp
        ring
    rw [map_mul, map_mul]
    rw [show p * X n - _ * _ = (p - bind₁ (![X 0, X 1] : Fin 2 → addSubmonoidInProof κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → addSubmonoidInProof κ 1) p)) * X n + bind₁ (![X 0, X 1] : Fin 2 → addSubmonoidInProof κ 2)
      (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → addSubmonoidInProof κ 1) p) * (X n - bind₁ (![X 0, X 1] : Fin 2 → addSubmonoidInProof κ 2)
        (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → addSubmonoidInProof κ 1) (X n))) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hn _)

theorem addSubmonoidEqEval (c0 c1 : κ) (A : addSubmonoidInProof κ 2) (y : Fin 2 → κ) :
    eval y (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → addSubmonoidInProof κ 1) A) =
      eval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] A := by
  have h1 : ∀ q : addSubmonoidInProof κ 1, eval y q = aeval y q := fun q => rfl
  have h2 : ∀ q : addSubmonoidInProof κ 2, eval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] q = aeval ![y 0, y 1, -(c0 * y 0 + c1 * y 1)] q :=
    fun q => rfl
  rw [h1, h2, aeval_bind₁]
  congr 2
  funext i
  fin_cases i <;> simp

theorem uMemIdeal (hL : ElimIsHomogeneousCondition κ) (A B : addSubmonoidInProof κ 2) (c0 c1 : κ) (hB0 : eval 0 B = 0)
    (h : ∀ y : Fin 3 → κ, eval y A = 0 → eval y B = 0 → y 2 + c0 * y 0 + c1 * y 1 = 0 → y = 0) (u : addSubmonoidInProof κ 2)
    (hu : (X 2 + C c0 * X 0 + C c1 * X 1) * u ∈ Ideal.span {A, B}) : u ∈ Ideal.span {A, B} := by
  have hsecImpl := addSubmonoidEqQ c0 c1
  have hcong := bindAddSubmonoid c0 c1
  have hResIdentity_10 := addSubmonoidEqEval c0 c1
  have hPowEqPowLePowOfLeOne : bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → addSubmonoidInProof κ 1) (X 2 + C c0 * X 0 + C c1 * X 1) = 0 := by
    simp
  have hAlgebraMapNeZero : (X 2 + C c0 * X 0 + C c1 * X 1 : addSubmonoidInProof κ 2) ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, 0, 1]) h0
    simp at this
  generalize hρ : (bind₁ (![X 0, X 1, -(C c0 * X 0 + C c1 * X 1)] : Fin 3 → addSubmonoidInProof κ 1)) = ρ at hsecImpl hcong hResIdentity_10 hPowEqPowLePowOfLeOne
  generalize hσ : (bind₁ (![X 0, X 1] : Fin 2 → addSubmonoidInProof κ 2)) = σ at hsecImpl hcong
  generalize hl : (X 2 + C c0 * X 0 + C c1 * X 1 : addSubmonoidInProof κ 2) = l at hcong hPowEqPowLePowOfLeOne hAlgebraMapNeZero hu
  have hkerImpl : ∀ x, ρ x = 0 → l ∣ x := fun x hx => by
    have := hcong x
    rwa [hx, map_zero, sub_zero] at this
  have hcop : IsRelPrime (ρ A) (ρ B) := by
    apply hL.1
    intro y hyA hyBImpl
    rw [hResIdentity_10] at hyA hyBImpl
    have := h _ hyA hyBImpl (by simp)
    funext i
    fin_cases i
    · simpa using congrFun this 0
    · simpa using congrFun this 1
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 hu
  have e1 : ρ α * ρ A + ρ β * ρ B = 0 := by
    have := congrArg ρ hαβ
    rw [map_add, map_mul, map_mul, map_mul, hPowEqPowLePowOfLeOne, zero_mul] at this
    exact this
  have hdvd : ρ A ∣ ρ β * ρ B := ⟨-ρ α, by linear_combination e1⟩
  obtain ⟨γ', hγ'⟩ := hcop.dvd_of_dvd_mul_right hdvd
  have hβ : ρ (β - σ γ' * A) = 0 := by
    rw [map_sub, map_mul, hsecImpl, hγ']
    ring
  obtain ⟨hAevalEqDFunLike, hAddBound_15⟩ := hkerImpl _ hβ
  have hα : ρ (α + σ γ' * B) = 0 := by
    have h3 : ρ (α + σ γ' * B) * ρ A = 0 := by
      have e2 : (α + σ γ' * B) * A = l * u - l * hAevalEqDFunLike * B := by linear_combination hαβ - B * hAddBound_15
      rw [← map_mul, e2, map_sub, map_mul, map_mul, map_mul, hPowEqPowLePowOfLeOne]
      ring
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h4
    · exfalso
      rw [h4, isRelPrime_zero_left] at hcop
      have h5 := (hcop.map (eval (0 : Fin 2 → κ))).ne_zero
      apply h5
      rw [hResIdentity_10]
      convert hB0 using 3
      funext i
      fin_cases i <;> simp
  obtain ⟨hOneBound_38, hα1⟩ := hkerImpl _ hα
  have e3Impl : l * u = l * (hOneBound_38 * A + hAevalEqDFunLike * B) := by
    linear_combination (-1 : addSubmonoidInProof κ 2) * hαβ + A * hα1 + B * hAddBound_15
  rw [mul_left_cancel₀ hAlgebraMapNeZero e3Impl]
  exact Ideal.mem_span_pair.2 ⟨hOneBound_38, hAevalEqDFunLike, rfl⟩

theorem addNeZero_21 (S : Set (Fin 3 → κ)) (hS : S.Finite) (h0 : (0 : Fin 3 → κ) ∉ S) :
    ∃ c0 c1 : κ, ∀ y ∈ S, y 2 + c0 * y 0 + c1 * y 1 ≠ 0 := by
  have hfin : (⋃ y ∈ S, {t : κ | (Polynomial.C (y 0) * Polynomial.X ^ 2 + Polynomial.C (y 1) * Polynomial.X +
      Polynomial.C (y 2)).IsRoot t}).Finite := by
    refine hS.biUnion fun y hy => Polynomial.finite_setOfPred_isRoot ?_
    intro hp
    have e0 := congrArg (fun p => Polynomial.coeff p 0) hp
    have e1 := congrArg (fun p => Polynomial.coeff p 1) hp
    have e2 := congrArg (fun p => Polynomial.coeff p 2) hp
    simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_C] at e0 e1 e2
    have hy0 : y = 0 := by
      funext i
      fin_cases i
      · simpa using e2
      · simpa using e1
      · simpa using e0
    exact h0 (hy0 ▸ hy)
  obtain ⟨t, ht⟩ := hfin.exists_notMem
  refine ⟨t ^ 2, t, fun y hy hz => ht ?_⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨y, hy, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  linear_combination hz

theorem notAlgebraicIndependent_4 : SubringPrimeCondition_3 κ := by
  unfold SubringPrimeCondition_3 TotalDegreeIdealCondition
  intro hL A B D u n hA hB hD gam_3 hBd hDd hN hu
  have core : ∀ v : addSubmonoidInProof κ 2, D * v ∈ Ideal.span {A, B} → v ∈ Ideal.span {A, B} := by
    intro v hvImpl
    have hS := evalIdentity_449 A B D hA.2 hB.2 hD.2 gam_3 hBd hDd hN
    obtain ⟨c0, c1, hc⟩ := addNeZero_21 _ hS (by
      intro h0
      rw [Set.mem_ofPred_eq, evalEqZero_153 D hD hDd] at h0
      exact zero_ne_one h0.2.2)
    have hV : ∀ y : Fin 3 → κ, eval y A = 0 → eval y B = 0 → y 2 + c0 * y 0 + c1 * y 1 = 0 → y = 0 := by
      intro y hyA hyBImpl uniformPoints_2
      by_contra hy0
      have hDy : eval y D ≠ 0 := fun h' => hy0 (hN y hyA hyBImpl h')
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (eval y D)⁻¹ hDd
      apply hc (z • y)
      · refine ⟨?_, ?_, ?_⟩
        · rw [show eval (z • y) A = aeval (z • y) A from rfl, aevalIdentity_156 hA.2 z y,
            show aeval y A = eval y A from rfl, hyA, mul_zero]
        · rw [show eval (z • y) B = aeval (z • y) B from rfl, aevalIdentity_156 hB.2 z y,
            show aeval y B = eval y B from rfl, hyBImpl, mul_zero]
        · rw [show eval (z • y) D = aeval (z • y) D from rfl, aevalIdentity_156 hD.2 z y,
            show aeval y D = eval y D from rfl, hz, inv_mul_cancel₀ hDy]
      · simp only [Pi.smul_apply, smul_eq_mul]
        linear_combination z * uniformPoints_2
    obtain ⟨m, hm⟩ := powMemIdeal_8 A B D hN (X 2 + C c0 * X 0 + C c1 * X 1) (by simp)
    have hlm : (X 2 + C c0 * X 0 + C c1 * X 1) ^ m * v ∈ Ideal.span {A, B} := by
      obtain ⟨a, w, hw, hwe⟩ := Ideal.mem_span_insert.1 hm
      obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.1 hw
      rw [hwe, ← hbc]
      have e : (a * A + (b * B + c * D)) * v = (a * v) * A + (b * v) * B + c * (D * v) := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) (Ideal.mul_mem_left _ _ hvImpl)
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have iter : ∀ k (w : addSubmonoidInProof κ 2), (X 2 + C c0 * X 0 + C c1 * X 1) ^ k * w ∈ Ideal.span {A, B} →
        w ∈ Ideal.span {A, B} := by
      intro k
      induction k with
      | zero => intro w hw; simpa using hw
      | succ k ih =>
        intro w hw
        apply uMemIdeal hL A B c0 c1 (evalEqZero_153 B hB hBd) hV
        apply ih
        rw [← mul_assoc, ← pow_succ]
        exact hw
    exact iter m v hlm
  induction n generalizing u with
  | zero => simpa using hu
  | succ n ih => exact core u (ih (D * u) (by rw [← mul_assoc, ← pow_succ]; exact hu))
theorem powDivisibility_76 (hcop : SubringPrimeCondition_5 κ) {N : ℕ} (g : FunctionFieldHeights.EncPrimrecCondition κ N) (q : addSubmonoidInProof κ N) (hq : Prime q) (h : submoduleMatrix_2 g q) :
    q ^ (g.d - 1) ∣ g.arithmeticEqMvPolynomial := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨q', hq', realInProof_54⟩ := hcop N g q hq
  have hd := g.d_pos
  have h1 : q ∣ g.pull q := by
    rw [hc]
    exact Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
  have h2 : q' ∣ q := (realInProof_54 q).1 h1
  obtain ⟨i0, hi0Impl⟩ := pderivDivisibility_2 hq' hq.squarefree h2
  have h3 : ¬ q ∣ g.pull (pderiv i0 q) := fun h' => hi0Impl ((realInProof_54 _).1 h')
  set J : Matrix (Fin (N + 1)) (Fin (N + 1)) (addSubmonoidInProof κ N) := Matrix.of fun i j => pderiv j (g.F i) with hJImpl
  set w : Fin (N + 1) → addSubmonoidInProof κ N := fun i => g.pull (pderiv i q) with hw
  clear_value J w
  have h4 : ∀ j, (Matrix.vecMul w J) j = q ^ (g.d - 1) * (C c * ((g.d : addSubmonoidInProof κ N) * pderiv j q)) := by
    intro j
    have h5 := g.pderivEqPull_2 q j
    rw [hc, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, smul_zero, add_zero] at h5
    simp only [Matrix.vecMul, dotProduct, hJImpl, hw, Matrix.of_apply]
    rw [← h5, nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  have h6Impl : J.det • w = Matrix.vecMul (Matrix.vecMul w J) J.adjugate := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have h7 : q ^ (g.d - 1) ∣ J.det * w i0 := by
    have h8Impl := congrFun h6Impl i0
    rw [Pi.smul_apply, smul_eq_mul] at h8Impl
    have h9Impl : (Matrix.vecMul (Matrix.vecMul w J) J.adjugate) i0 =
        ∑ j, (Matrix.vecMul w J) j * J.adjugate j i0 := rfl
    rw [h8Impl, h9Impl]
    simp only [h4]
    exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_right (dvd_mul_right _ _) _
  rw [hw, hJImpl] at h7
  exact hq.pow_dvd_of_dvd_mul_right _ h3 h7

theorem submoduleMatrix_200 {N : ℕ} (f : FunctionFieldHeights.EncPrimrecCondition κ N) (q : addSubmonoidInProof κ N) (l n : ℕ) (h : submoduleMatrix_2 (f.pow l) q) :
    submoduleMatrix_2 (f.pow (l * n)) q := by
  induction n with
  | zero => exact ⟨1, by rw [Nat.mul_zero, EncPrimrecCondition.pullEqA, EncPrimrecCondition.powIdentity_24, _root_.pow_zero, _root_.pow_one, C_1, one_mul]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨c', hc'⟩ := ih
    refine ⟨c * c' ^ (f.pow l).d, ?_⟩
    have hC : (f.pow (l * n)).pull (C c) = C c := bind₁_C_right _ _
    rw [Nat.mul_succ, EncPrimrecCondition.addEqPullDPos, EncPrimrecCondition.pullDPosEqPull, hc, map_mul, map_pow, hc', EncPrimrecCondition.pullDPosEqMul, hC,
      mul_pow, ← pow_mul, map_mul, C_pow]
    ring

theorem powDivisibilitySubmoduleMatrix : SubringSubmoduleMatrixCondition κ := by
  intro hcop N f hd
  refine ⟨fun q hq h => powDivisibility_76 hcop f q hq h, fun q l n h => submoduleMatrix_200 f q l n h,
    fun s hs hs' => ?_⟩
  classical
  let lq : addSubmonoidInProof κ N → ℕ := fun q => if h : ∃ l, 0 < l ∧ submoduleMatrix_2 (f.pow l) q then Classical.choose h else 1
  have hlq : ∀ q ∈ s, 0 < lq q ∧ submoduleMatrix_2 (f.pow (lq q)) q := fun q hq => by
    have h := (hs q hq).2.2
    simp only [lq, h, ↓reduceDIte]
    exact Classical.choose_spec h
  have hfix : ∀ q ∈ s, submoduleMatrix_2 (f.pow (∏ q ∈ s, lq q)) q := fun q hq => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem lq hq
    rw [hm]
    exact submoduleMatrix_200 f q _ m (hlq q hq).2
  have hL0Impl : 0 < ∏ q ∈ s, lq q := Finset.prod_pos fun q hq => (hlq q hq).1
  generalize ∏ q ∈ s, lq q = L at hfix hL0Impl
  have hgd : 2 ≤ (f.pow L).d := by
    rw [EncPrimrecCondition.powIdentity_24]
    exact hd.trans (Nat.le_self_pow (by omega) _)
  generalize f.pow L = g at hfix hgd
  have hdvd : ∏ q ∈ s, q ^ (g.d - 1) ∣ g.arithmeticEqMvPolynomial := by
    refine Finset.prod_dvd_of_isRelPrime (fun q hq q' hq' hNeInProof => ?_)
      fun q hq => powDivisibility_76 hcop g q (hs q hq).1 (hfix q hq)
    have hr : IsRelPrime q q' := (hs q hq).1.irreducible.isRelPrime_iff_not_dvd.2 fun hRangeNotMem =>
      hNeInProof (hs' q hq q' hq' (((hs q hq).1.dvd_prime_iff_associated (hs q' hq').1).1 hRangeNotMem))
    exact hr.pow
  have hform : ∀ q ∈ s, (q ^ (g.d - 1)).IsHomogeneous ((g.d - 1) * q.totalDegree) := fun q hq =>
    mul_comm (q.totalDegree) (g.d - 1) ▸ (hs q hq).2.1.2.pow (g.d - 1)
  have hIsHomogeneousIdentity_6 := IsHomogeneous.prod s (fun q => q ^ (g.d - 1)) (fun q => (g.d - 1) * q.totalDegree) hform
  have hNeInProof : ∏ q ∈ s, q ^ (g.d - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => pow_ne_zero _ (hs q hq).1.ne_zero
  have h1 := hIsHomogeneousIdentity_6.totalDegree hNeInProof
  have h2 := totalDegree_le_of_dvd_of_isDomain hdvd g.valueNeZero_18
  have h3 := g.isHomogeneousInProof_2.totalDegree g.valueNeZero_18
  rw [h1, h3, ← Finset.mul_sum] at h2
  rw [mul_comm (N + 1) (g.d - 1)] at h2
  exact Nat.le_of_mul_le_mul_left h2 (show 0 < g.d - 1 by omega)
noncomputable def crossProductInProof_2 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) : κ :=
  t 0 0 0 * (a 0 * b 0 * c 0) + t 1 1 1 * (a 1 * b 1 * c 1) + t 2 2 2 * (a 2 * b 2 * c 2)
  + t 0 0 1 * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + t 0 0 2 * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + t 0 1 1 * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + t 0 2 2 * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + t 1 1 2 * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + t 1 2 2 * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + t 0 1 2 * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem pderivIdentity_31 (i j : Fin 3) (p : addSubmonoidInProof κ 2) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add]
    rw [hp]
    simp only [Pi.single_apply]
    split_ifs <;> simp <;> ring

theorem evalIdentity_329 (φ : addSubmonoidInProof κ 2) (n : ℕ) (h : φ.IsHomogeneous n) (y : Fin 3 → κ) :
    ∑ i : Fin 3, y i * eval y (pderiv i φ) = n * eval y φ := by
  have := congrArg (eval y) h.sum_X_mul_pderiv
  simpa [map_sum, nsmul_eq_mul] using this

theorem evalIdentity_357 (φ : addSubmonoidInProof κ 2) (h : φ.IsHomogeneous 0) (y : Fin 3 → κ) :
    eval y φ = eval 0 φ := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h]; simp

theorem evalIdentity_305 (q : addSubmonoidInProof κ 2) (hq : q.IsHomogeneous 3) :
    ∃ t : Fin 3 → Fin 3 → Fin 3 → κ, (∀ y, eval y q = crossProductInProof_2 t y y y / 6) ∧
      ∀ v y, eval y (mNePolynomial v q) = crossProductInProof_2 t y y v / 2 := by
  set t : Fin 3 → Fin 3 → Fin 3 → κ := fun i j k => eval 0 (pderiv k (pderiv j (pderiv i q))) with ht
  have hUnionIdentity_3 : ∀ i j k, t i j k = t j i k := by
    intro i j k; simp only [ht, pderivIdentity_31 i j q]
  have hSubNeSubNeZero_3 : ∀ i j k, t i j k = t i k j := by
    intro i j k; simp only [ht, pderivIdentity_31 j k (pderiv i q)]
  have h2 : ∀ i, (pderiv i q).IsHomogeneous 2 := fun i => hq.pderiv
  have h1 : ∀ i j, (pderiv j (pderiv i q)).IsHomogeneous 1 := fun i j => (h2 i).pderiv
  have h0 : ∀ i j k, (pderiv k (pderiv j (pderiv i q))).IsHomogeneous 0 := fun i j k => (h1 i j).pderiv
  have g1 : ∀ (i j : Fin 3) (y : Fin 3 → κ), eval y (pderiv j (pderiv i q)) = ∑ k : Fin 3, y k * t i j k := by
    intro i j y
    have := evalIdentity_329 _ 1 (h1 i j) y
    simp only [Nat.cast_one, one_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [evalIdentity_357 _ (h0 i j k) y]
  have g2 : ∀ (i : Fin 3) (y : Fin 3 → κ), eval y (pderiv i q) = (∑ j : Fin 3, y j * ∑ k : Fin 3, y k * t i j k) / 2 := by
    intro i y
    have := evalIdentity_329 _ 2 (h2 i) y
    simp only [g1] at this
    rw [this]; push_cast; ring
  have continuousLinearMapInProof : ∀ (y : Fin 3 → κ), eval y q = (∑ i : Fin 3, y i * ((∑ j : Fin 3, y j * ∑ k : Fin 3, y k * t i j k) / 2)) / 3 := by
    intro y
    have := evalIdentity_329 _ 3 hq y
    simp only [g2] at this
    rw [this]; push_cast; ring
  have hCrossProduct : t 0 1 0 = t 0 0 1 := (hSubNeSubNeZero_3 0 1 0)
  have hCrossProduct_10 : t 0 2 0 = t 0 0 2 := (hSubNeSubNeZero_3 0 2 0)
  have hCrossProduct_8 : t 0 2 1 = t 0 1 2 := (hSubNeSubNeZero_3 0 2 1)
  have hMulEqDivDiv : t 1 0 0 = t 0 0 1 := ((hUnionIdentity_3 1 0 0).trans (hSubNeSubNeZero_3 0 1 0))
  have hCrossProduct_6 : t 1 0 1 = t 0 1 1 := (hUnionIdentity_3 1 0 1)
  have hCrossProduct_7 : t 1 0 2 = t 0 1 2 := (hUnionIdentity_3 1 0 2)
  have hPowIdentity_90 : t 1 1 0 = t 0 1 1 := ((hSubNeSubNeZero_3 1 1 0).trans (hUnionIdentity_3 1 0 1))
  have hCrossProduct_2 : t 1 2 0 = t 0 1 2 := ((hSubNeSubNeZero_3 1 2 0).trans (hUnionIdentity_3 1 0 2))
  have hCrossProduct_9 : t 1 2 1 = t 1 1 2 := (hSubNeSubNeZero_3 1 2 1)
  have hSubmoduleZModIdentity_19 : t 2 0 0 = t 0 0 2 := ((hUnionIdentity_3 2 0 0).trans (hSubNeSubNeZero_3 0 2 0))
  have hCrossProduct_13 : t 2 0 1 = t 0 1 2 := ((hUnionIdentity_3 2 0 1).trans (hSubNeSubNeZero_3 0 2 1))
  have hCrossProduct_11 : t 2 0 2 = t 0 2 2 := (hUnionIdentity_3 2 0 2)
  have hMulIdentity_123 : t 2 1 0 = t 0 1 2 := (((hUnionIdentity_3 2 1 0).trans (hSubNeSubNeZero_3 1 2 0)).trans (hUnionIdentity_3 1 0 2))
  have hCrossProduct_14 : t 2 1 1 = t 1 1 2 := ((hUnionIdentity_3 2 1 1).trans (hSubNeSubNeZero_3 1 2 1))
  have hCrossProduct_12 : t 2 1 2 = t 1 2 2 := (hUnionIdentity_3 2 1 2)
  have hCrossProduct_5 : t 2 2 0 = t 0 2 2 := ((hSubNeSubNeZero_3 2 2 0).trans (hUnionIdentity_3 2 0 2))
  have hCrossProduct_3 : t 2 2 1 = t 1 2 2 := ((hSubNeSubNeZero_3 2 2 1).trans (hUnionIdentity_3 2 1 2))
  refine ⟨t, fun y => ?_, fun v y => ?_⟩
  · rw [continuousLinearMapInProof]
    simp only [Fin.sum_univ_three, hCrossProduct, hCrossProduct_10, hCrossProduct_8, hMulEqDivDiv, hCrossProduct_6, hCrossProduct_7, hPowIdentity_90, hCrossProduct_2, hCrossProduct_9, hSubmoduleZModIdentity_19, hCrossProduct_13, hCrossProduct_11, hMulIdentity_123, hCrossProduct_14, hCrossProduct_12, hCrossProduct_5, hCrossProduct_3]
    unfold crossProductInProof_2; ring
  · have : eval y (mNePolynomial v q) = ∑ i : Fin 3, v i * eval y (pderiv i q) := by
      simp [mNePolynomial, map_sum]
    rw [this]
    simp only [g2, Fin.sum_univ_three, hCrossProduct, hCrossProduct_10, hCrossProduct_8, hMulEqDivDiv, hCrossProduct_6, hCrossProduct_7, hPowIdentity_90, hCrossProduct_2, hCrossProduct_9, hSubmoduleZModIdentity_19, hCrossProduct_13, hCrossProduct_11, hMulIdentity_123, hCrossProduct_14, hCrossProduct_12, hCrossProduct_5, hCrossProduct_3]
    unfold crossProductInProof_2; ring

theorem yiEqAdd (n S R yi algebraicIndependentElim bi : κ) (h : n ≠ 0) (e : yi * n = S * algebraicIndependentElim + R * bi) :
    yi = S / n * algebraicIndependentElim + R / n * bi := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
  exact e

theorem yEqAdd_2 (a b y : Fin 3 → κ) (hab : crossProduct a b ≠ 0)
    (hy : crossProduct a b ⬝ᵥ y = 0) : ∃ s r : κ, y = s • a + r • b := by
  rw [cross_apply] at hab hy
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hy
  have hNeInProof : a 1 * b 2 - a 2 * b 1 ≠ 0 ∨ a 2 * b 0 - a 0 * b 2 ≠ 0 ∨ a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    by_contra h
    push Not at h
    apply hab
    ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  rcases hNeInProof with h | h | h
  · have h0 := yiEqAdd (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 0) (a 0) (b 0) h
      (by linear_combination hy)
    have h1 := yiEqAdd (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 1) (a 1) (b 1) h
      (by ring)
    have h2 := yiEqAdd (a 1 * b 2 - a 2 * b 1) (y 1 * b 2 - y 2 * b 1) (a 1 * y 2 - a 2 * y 1) (y 2) (a 2) (b 2) h
      (by ring)
    refine ⟨(y 1 * b 2 - y 2 * b 1) / (a 1 * b 2 - a 2 * b 1), (a 1 * y 2 - a 2 * y 1) / (a 1 * b 2 - a 2 * b 1), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2
  · have h0 := yiEqAdd (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 0) (a 0) (b 0) h
      (by ring)
    have h1 := yiEqAdd (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 1) (a 1) (b 1) h
      (by linear_combination hy)
    have h2 := yiEqAdd (a 2 * b 0 - a 0 * b 2) (y 2 * b 0 - y 0 * b 2) (a 2 * y 0 - a 0 * y 2) (y 2) (a 2) (b 2) h
      (by ring)
    refine ⟨(y 2 * b 0 - y 0 * b 2) / (a 2 * b 0 - a 0 * b 2), (a 2 * y 0 - a 0 * y 2) / (a 2 * b 0 - a 0 * b 2), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2
  · have h0 := yiEqAdd (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 0) (a 0) (b 0) h
      (by ring)
    have h1 := yiEqAdd (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 1) (a 1) (b 1) h
      (by ring)
    have h2 := yiEqAdd (a 0 * b 1 - a 1 * b 0) (y 0 * b 1 - y 1 * b 0) (a 0 * y 1 - a 1 * y 0) (y 2) (a 2) (b 2) h
      (by linear_combination hy)
    refine ⟨(y 0 * b 1 - y 1 * b 0) / (a 0 * b 1 - a 1 * b 0), (a 0 * y 1 - a 1 * y 0) / (a 0 * b 1 - a 1 * b 0), ?_⟩
    ext i; fin_cases i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      first | exact h0 | exact h1 | exact h2

theorem powIdentity_819 (t : Fin 3 → Fin 3 → Fin 3 → κ) (c : κ) (y z : Fin 3 → κ) :
    crossProductInProof_2 t (c • y) (c • y) z = c ^ 2 * crossProductInProof_2 t y y z := by
  unfold crossProductInProof_2; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem mulIdentity_1515 (t : Fin 3 → Fin 3 → Fin 3 → κ) (c : κ) (y z : Fin 3 → κ) :
    crossProductInProof_2 t y y (c • z) = c * crossProductInProof_2 t y y z := by
  unfold crossProductInProof_2; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem crossProductIdentity_4 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y u : Fin 3 → κ) :
    crossProductInProof_2 t y y u = u 0 * crossProductInProof_2 t y y ![1, 0, 0] + u 1 * crossProductInProof_2 t y y ![0, 1, 0]
      + u 2 * crossProductInProof_2 t y y ![0, 0, 1] := by
  simp [crossProductInProof_2]; ring

theorem crossProductIdentity_2 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) (x : κ) :
    crossProductInProof_2 t y y ![1, x, x ^ 2] = crossProductInProof_2 t y y ![1, 0, 0] + crossProductInProof_2 t y y ![0, 1, 0] * x
      + crossProductInProof_2 t y y ![0, 0, 1] * x ^ 2 := by
  simp [crossProductInProof_2]; ring

theorem addEqPow_31 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (s r : κ) :
    crossProductInProof_2 t (s • a + r • b) (s • a + r • b) (s • a + r • b) =
      s ^ 3 * crossProductInProof_2 t a a a + s ^ 2 * r * (3 * crossProductInProof_2 t a a b)
        + s * r ^ 2 * (3 * crossProductInProof_2 t a b b) + r ^ 3 * crossProductInProof_2 t b b b := by
  unfold crossProductInProof_2; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

noncomputable def polynomialInProof_76 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) :
    Polynomial κ :=
  Polynomial.C (crossProductInProof_2 t a a a) * Polynomial.X ^ 3
    + Polynomial.C (3 * crossProductInProof_2 t a a b) * Polynomial.X ^ 2
    + Polynomial.C (3 * crossProductInProof_2 t a b b) * Polynomial.X + Polynomial.C (crossProductInProof_2 t b b b)

noncomputable def polynomialInProof_84 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) :
    Polynomial κ :=
  Polynomial.C (crossProductInProof_2 t y y ![1, 0, 0]) + Polynomial.C (crossProductInProof_2 t y y ![0, 1, 0]) * Polynomial.X
    + Polynomial.C (crossProductInProof_2 t y y ![0, 0, 1]) * Polynomial.X ^ 2

theorem polynomialEqAdd_3 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (x : κ) :
    Polynomial.eval x (polynomialInProof_76 t a b) =
      crossProductInProof_2 t (x • a + (1 : κ) • b) (x • a + (1 : κ) • b) (x • a + (1 : κ) • b) := by
  rw [addEqPow_31]
  simp only [polynomialInProof_76, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  ring

theorem polynomialEqPow_5 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y : Fin 3 → κ) (x : κ) :
    Polynomial.eval x (polynomialInProof_84 t y) = crossProductInProof_2 t y y ![1, x, x ^ 2] := by
  rw [crossProductIdentity_2]
  simp only [polynomialInProof_84, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]

theorem polynomialNeZero_29 (t : Fin 3 → Fin 3 → Fin 3 → κ) (y u : Fin 3 → κ)
    (hu : crossProductInProof_2 t y y u ≠ 0) : polynomialInProof_84 t y ≠ 0 := by
  intro h0
  apply hu
  have e0 := polynomialEqPow_5 t y 0
  have e1 := polynomialEqPow_5 t y 1
  have e2 := polynomialEqPow_5 t y (-1)
  rw [h0, Polynomial.eval_zero, crossProductIdentity_2] at e0 e1 e2
  rw [crossProductIdentity_4]
  have h0Impl : crossProductInProof_2 t y y ![1, 0, 0] = 0 := by linear_combination -e0
  have h1Impl : crossProductInProof_2 t y y ![0, 1, 0] = 0 := by linear_combination (-1/2 : κ) * e1 + (1/2 : κ) * e2
  have h2' : crossProductInProof_2 t y y ![0, 0, 1] = 0 := by
    linear_combination (-1/2 : κ) * e1 + (-1/2 : κ) * e2 + e0
  rw [h0Impl, h1Impl, h2']; ring

theorem addEqZero_25 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b : Fin 3 → κ) (hab : crossProduct a b ≠ 0)
    (hplImpl : ∃ s r : κ, crossProductInProof_2 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (hsmImpl : ∀ s r : κ, s • a + r • b ≠ 0 →
      crossProductInProof_2 t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
      ∃ u, crossProductInProof_2 t (s • a + r • b) (s • a + r • b) u ≠ 0) :
    ∃ w : Fin 3 → κ, ∀ s r : κ,
      crossProductInProof_2 t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
      crossProductInProof_2 t (s • a + r • b) (s • a + r • b) w = 0 → s • a + r • b = 0 := by
  classical
  have hf : polynomialInProof_76 t a b ≠ 0 := by
    intro h0
    obtain ⟨s, r, hsr⟩ := hplImpl
    apply hsr
    have e0 := polynomialEqAdd_3 t a b 0
    have e1 := polynomialEqAdd_3 t a b 1
    have e2 := polynomialEqAdd_3 t a b (-1)
    have e3Impl := polynomialEqAdd_3 t a b 2
    rw [h0, Polynomial.eval_zero, addEqPow_31] at e0 e1 e2 e3Impl
    have hc0 : crossProductInProof_2 t b b b = 0 := by linear_combination -e0
    have hc2Impl : 3 * crossProductInProof_2 t a a b = 0 := by
      linear_combination (-1/2 : κ) * e1 + (-1/2 : κ) * e2 + e0
    have hc3 : crossProductInProof_2 t a a a = 0 := by
      linear_combination (-1/6 : κ) * e3Impl + (1/2 : κ) * e1 + (1/6 : κ) * e2 + (-1/2 : κ) * e0
    have hc1 : 3 * crossProductInProof_2 t a b b = 0 := by
      linear_combination (-1/2 : κ) * e1 + (1/2 : κ) * e2 - hc3
    rw [addEqPow_31]
    linear_combination s ^ 3 * hc3 + s ^ 2 * r * hc2Impl + s * r ^ 2 * hc1 + r ^ 3 * hc0
  let y1Impl : Fin 3 → κ := (1 : κ) • a + (0 : κ) • b
  let S : Finset κ := ((polynomialInProof_76 t a b).roots.toFinset.biUnion
      fun σ => (polynomialInProof_84 t (σ • a + (1 : κ) • b)).roots.toFinset) ∪
    (polynomialInProof_84 t y1Impl).roots.toFinset
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset S
  refine ⟨![1, x, x ^ 2], ?_⟩
  intro s r hF hT
  by_contra hy
  by_cases hr : r = 0
  · subst hr
    have hy1 : s • a + (0 : κ) • b = s • y1Impl := by ext i; simp [y1Impl]
    rw [hy1] at hF hT hy
    have hs : s ≠ 0 := by rintro rfl; exact hy (zero_smul _ _)
    have hSmulZeroDistinct : y1Impl ≠ 0 := by rintro h; exact hy (by rw [h, smul_zero])
    rw [powIdentity_819, mulIdentity_1515] at hF
    rw [powIdentity_819] at hT
    have hF1Impl : crossProductInProof_2 t y1Impl y1Impl y1Impl = 0 := by
      rcases mul_eq_zero.1 hF with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hs
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hs
        · exact h'
    have coefficientNormInProof : crossProductInProof_2 t y1Impl y1Impl ![1, x, x ^ 2] = 0 := by
      rcases mul_eq_zero.1 hT with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hs
      · exact h
    obtain ⟨u, hu⟩ := hsmImpl 1 0 hSmulZeroDistinct hF1Impl
    have hg := polynomialNeZero_29 t y1Impl u hu
    apply hx
    refine Finset.mem_union_right _ ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, polynomialEqPow_5]
    exact coefficientNormInProof
  · set σ := s / r
    have hy2 : s • a + r • b = r • (σ • a + (1 : κ) • b) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, σ]; field_simp
    rw [hy2] at hF hT hy
    have hAddNeSmulZero : σ • a + (1 : κ) • b ≠ 0 := by rintro h; exact hy (by rw [h, smul_zero])
    rw [powIdentity_819, mulIdentity_1515] at hF
    rw [powIdentity_819] at hT
    have hF1Impl : crossProductInProof_2 t (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) = 0 := by
      rcases mul_eq_zero.1 hF with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hr
        · exact h'
    have coefficientNormInProof : crossProductInProof_2 t (σ • a + (1 : κ) • b) (σ • a + (1 : κ) • b) ![1, x, x ^ 2] = 0 := by
      rcases mul_eq_zero.1 hT with h | h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h) hr
      · exact h
    obtain ⟨u, hu⟩ := hsmImpl σ 1 hAddNeSmulZero hF1Impl
    have hg := polynomialNeZero_29 t _ u hu
    apply hx
    refine Finset.mem_union_left _ ?_
    rw [Finset.mem_biUnion]
    refine ⟨σ, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot, polynomialEqAdd_3]
      exact hF1Impl
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hg, Polynomial.IsRoot, polynomialEqPow_5]
      exact coefficientNormInProof

noncomputable def crossProductInProof_4 (R : Type) [CommRing R] (t : Fin 3 → Fin 3 → Fin 3 → R)
    (a b c : Fin 3 → R) : R :=
  t 0 0 0 * (a 0 * b 0 * c 0) + t 1 1 1 * (a 1 * b 1 * c 1) + t 2 2 2 * (a 2 * b 2 * c 2)
  + t 0 0 1 * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + t 0 0 2 * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + t 0 1 1 * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + t 0 2 2 * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + t 1 1 2 * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + t 1 2 2 * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + t 0 1 2 * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem unfoldMapAddGt (R S : Type) [CommRing R] [CommRing S] (f : R →+* S)
    (t : Fin 3 → Fin 3 → Fin 3 → R) (a b c : Fin 3 → R) :
    f (crossProductInProof_4 R t a b c) = crossProductInProof_4 S (fun i j k => f (t i j k))
      (fun i => f (a i)) (fun i => f (b i)) (fun i => f (c i)) := by
  unfold crossProductInProof_4
  simp only [map_add, map_mul]

theorem sumIdentity_625 (t : Fin 3 → Fin 3 → Fin 3 → κ) (v x y : Fin 3 → κ) :
    ∑ j, crossProductInProof_2 t (fun i => if i = j then 1 else 0) x y * v j = crossProductInProof_2 t v x y := by
  simp only [crossProductInProof_2, Fin.sum_univ_three]
  simp
  ring

noncomputable def matrixMvPolynomial_31 (t : Fin 3 → Fin 3 → Fin 3 → κ) (b : Fin 3 → κ) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) κ) :=
  Matrix.of ![fun j => crossProductInProof_4 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => X i) (fun i => X i),
    fun j => crossProductInProof_4 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => X i) (fun i => C (b i)),
    fun j => crossProductInProof_4 _ (fun i k l => C (t i k l))
      (fun i => if i = j then 1 else 0) (fun i => C (b i)) (fun i => C (b i))]

theorem evalEqMatrix_9 (t : Fin 3 → Fin 3 → Fin 3 → κ) (b a : Fin 3 → κ) :
    (eval a).mapMatrix (matrixMvPolynomial_31 t b) = Matrix.of ![
      fun j => crossProductInProof_2 t (fun i => if i = j then 1 else 0) a a,
      fun j => crossProductInProof_2 t (fun i => if i = j then 1 else 0) a b,
      fun j => crossProductInProof_2 t (fun i => if i = j then 1 else 0) b b] := by
  ext r j
  fin_cases r <;>
  · simp only [matrixMvPolynomial_31, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      unfoldMapAddGt, eval_C, eval_X, apply_ite, map_one, map_zero, Fin.reduceFinMk,
      Matrix.cons_val, Fin.isValue]
    rfl

theorem crossProductDistinct (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : addSubmonoidInProof κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0) :
    ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      ∀ s r : κ, crossProductInProof_2 t v (s • a + r • b) (s • a + r • b) = 0 := by
  let b : Fin 3 → κ := fun i => if i = 0 then 1 else 0
  have hb0Impl : b ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [b] at this
  have h0 : eval 0 (matrixMvPolynomial_31 t b).det = 0 := by
    rw [RingHom.map_det, evalEqMatrix_9]
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro j
    simp [crossProductInProof_2]
  obtain ⟨a, ha0, hna, hA⟩ := hz _ h0 b hb0Impl
  rw [RingHom.map_det, evalEqMatrix_9] at hA
  obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
  have h1 : crossProductInProof_2 t v a a = 0 := by
    have := congrFun hvImpl 0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero, Pi.zero_apply] at this
    rwa [sumIdentity_625] at this
  have h2 : crossProductInProof_2 t v a b = 0 := by
    have := congrFun hvImpl 1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.zero_apply] at this
    rwa [sumIdentity_625] at this
  have h3 : crossProductInProof_2 t v b b = 0 := by
    have := congrFun hvImpl 2
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val, Pi.zero_apply] at this
    rwa [sumIdentity_625] at this
  have hSubringIdentityNeRoot : a 0 = 0 := by
    simpa [b, dotProduct, Fin.sum_univ_three] using hna
  refine ⟨v, a, b, hv0Impl, ?_, ?_⟩
  · intro h
    apply ha0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp [cross_apply, b] at e1 e2
    funext i
    fin_cases i
    · simpa using hSubringIdentityNeRoot
    · simpa using e2
    · simpa using e1
  · intro s r
    unfold crossProductInProof_2 at h1 h2 h3 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination s ^ 2 * h1 + 2 * s * r * h2 + r ^ 2 * h3

theorem unfoldEqInProof_70 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    crossProductInProof_2 t a b c = crossProductInProof_2 t b a c := by
  unfold crossProductInProof_2; ring

theorem unfoldEqInProof_22 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    crossProductInProof_2 t a b c = crossProductInProof_2 t a c b := by
  unfold crossProductInProof_2; ring

theorem addEqPow_41 (t : Fin 3 → Fin 3 → Fin 3 → κ) (x y : Fin 3 → κ) (s r : κ) :
    crossProductInProof_2 t (s • x + r • y) (s • x + r • y) (s • x + r • y) =
      s ^ 3 * crossProductInProof_2 t x x x + 3 * s ^ 2 * r * crossProductInProof_2 t x x y
        + 3 * s * r ^ 2 * crossProductInProof_2 t y y x + r ^ 3 * crossProductInProof_2 t y y y := by
  unfold crossProductInProof_2; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem crossProductEqZero_2 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hplImpl : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, crossProductInProof_2 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (p y : Fin 3 → κ) (hp : ∀ u, crossProductInProof_2 t p p u = 0) (hy : ∀ u, crossProductInProof_2 t y y u = 0) :
    crossProduct y p = 0 := by
  by_contra h
  obtain ⟨s, r, hNeInProof⟩ := hplImpl y p h
  apply hNeInProof
  rw [addEqPow_41, hy, hy, hp, hp]
  ring

noncomputable def mvPolynomialInProof_933 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (a b c : Fin 3 → MvPolynomial (Fin 3) κ) : MvPolynomial (Fin 3) κ :=
  C (t 0 0 0) * (a 0 * b 0 * c 0) + C (t 1 1 1) * (a 1 * b 1 * c 1) + C (t 2 2 2) * (a 2 * b 2 * c 2)
  + C (t 0 0 1) * (a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0)
  + C (t 0 0 2) * (a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0)
  + C (t 0 1 1) * (a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0)
  + C (t 0 2 2) * (a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0)
  + C (t 1 1 2) * (a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1)
  + C (t 1 2 2) * (a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1)
  + C (t 0 1 2) * (a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0
      + a 2 * b 0 * c 1 + a 2 * b 1 * c 0)

theorem evalIdentity_393 (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (a b c : Fin 3 → MvPolynomial (Fin 3) κ) (y : Fin 3 → κ) :
    eval y (mvPolynomialInProof_933 t a b c) =
      crossProductInProof_2 t (fun i => eval y (a i)) (fun i => eval y (b i)) (fun i => eval y (c i)) := by
  unfold mvPolynomialInProof_933 crossProductInProof_2
  simp only [map_add, map_mul, eval_C]

theorem lIdentityDistinct (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : addSubmonoidInProof κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0)
    (c : Fin 3 → κ) (n : Fin 3 → κ) (hn : n ≠ 0) (lIdentity : Bool) :
    ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧
      (if lIdentity then crossProductInProof_2 t y y y else crossProductInProof_2 t c y y) = 0 := by
  have hA := hz (mvPolynomialInProof_933 t (if lIdentity then (fun i => X i) else (fun i => C (c i)))
    (fun i => X i) (fun i => X i)) ?_ n hn
  · obtain ⟨y, hy0, hny, hy⟩ := hA
    refine ⟨y, hy0, hny, ?_⟩
    rw [evalIdentity_393] at hy
    cases lIdentity <;> simpa using hy
  · rw [evalIdentity_393]
    unfold crossProductInProof_2
    cases lIdentity <;> simp

noncomputable def crossProductInProof_3 (e1 e2 p x : Fin 3 → κ) : Fin 3 → κ :=
  x 0 • e1 + x 1 • e2 + x 2 • p

theorem unfoldAddApplyGt (t : Fin 3 → Fin 3 → Fin 3 → κ) (e1 e2 p x y z : Fin 3 → κ) :
    crossProductInProof_2 t (crossProductInProof_3 e1 e2 p x) (crossProductInProof_3 e1 e2 p y)
      (crossProductInProof_3 e1 e2 p z) =
    crossProductInProof_2 (fun i j k => crossProductInProof_2 t (![e1, e2, p] i) (![e1, e2, p] j) (![e1, e2, p] k)) x y z := by
  unfold crossProductInProof_2 crossProductInProof_3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem addIdentity_1107 (e1 e2 p x y : Fin 3 → κ) (s r : κ) :
    crossProductInProof_3 e1 e2 p (s • x + r • y) =
      s • crossProductInProof_3 e1 e2 p x + r • crossProductInProof_3 e1 e2 p y := by
  unfold crossProductInProof_3
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem yIdentity_71 (e1 e2 p : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (y : Fin 3 → κ) : ∃ x, y = crossProductInProof_3 e1 e2 p x := by
  refine ⟨![y ⬝ᵥ crossProduct e2 p / (crossProduct e1 e2 ⬝ᵥ p),
    y ⬝ᵥ crossProduct p e1 / (crossProduct e1 e2 ⬝ᵥ p),
    y ⬝ᵥ crossProduct e1 e2 / (crossProduct e1 e2 ⬝ᵥ p)], ?_⟩
  have key : ∀ i, (y ⬝ᵥ crossProduct e2 p) * e1 i + (y ⬝ᵥ crossProduct p e1) * e2 i
      + (y ⬝ᵥ crossProduct e1 e2) * p i = y i * (crossProduct e1 e2 ⬝ᵥ p) := by
    intro i; fin_cases i <;>
    · simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue]
      ring
  unfold crossProductInProof_3
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hk := key i
  generalize crossProduct e1 e2 ⬝ᵥ p = D at hD hk ⊢
  field_simp
  first
  | linear_combination hk
  | linear_combination (-2) * hk
  | linear_combination 2 * hk
  | linear_combination (-1) * hk

theorem xEqZero_54 (e1 e2 p x : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (hx : crossProductInProof_3 e1 e2 p x = 0) : x = 0 := by
  have h0 : crossProductInProof_3 e1 e2 p x ⬝ᵥ crossProduct e2 p = x 0 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold crossProductInProof_3; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have h1 : crossProductInProof_3 e1 e2 p x ⬝ᵥ crossProduct p e1 = x 1 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold crossProductInProof_3; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have h2 : crossProductInProof_3 e1 e2 p x ⬝ᵥ crossProduct e1 e2 = x 2 * (crossProduct e1 e2 ⬝ᵥ p) := by
    unfold crossProductInProof_3; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hx, zero_dotProduct] at h0 h1 h2
  ext i; fin_cases i
  · exact (mul_eq_zero.mp h0.symm).resolve_right hD
  · exact (mul_eq_zero.mp h1.symm).resolve_right hD
  · exact (mul_eq_zero.mp h2.symm).resolve_right hD

theorem crossProductEqZero (e1 e2 p x y : Fin 3 → κ) (hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0)
    (h : crossProduct (crossProductInProof_3 e1 e2 p x) (crossProductInProof_3 e1 e2 p y) = 0) :
    crossProduct x y = 0 := by
  have key : ∀ w : Fin 3 → κ, crossProduct (crossProductInProof_3 e1 e2 p x)
      (crossProductInProof_3 e1 e2 p y) ⬝ᵥ crossProductInProof_3 e1 e2 p w =
      (crossProduct x y ⬝ᵥ w) * (crossProduct e1 e2 ⬝ᵥ p) := by
    intro w
    unfold crossProductInProof_3; simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  rw [h] at key
  have k2Impl : ∀ w : Fin 3 → κ, crossProduct x y ⬝ᵥ w = 0 := fun w =>
    (mul_eq_zero.mp (by rw [← key w, zero_dotProduct])).resolve_right hD
  ext i
  have := k2Impl (Pi.single i 1)
  simpa [dotProduct_single] using this

theorem lamEqZero_9 (t : Fin 3 → Fin 3 → Fin 3 → κ) (hValueEqZero_57 : t 0 0 2 = 0) (hValueEqZero_63 : t 0 2 2 = 0)
    (hValueEqZero_38 : t 1 2 2 = 0) (hValueEqZero_50 : t 2 2 2 = 0) (α β γ lam mu : κ)
    (E1Impl : α * t 0 0 0 + β * t 0 0 1 + 2 * lam * β * t 0 1 2 = 0)
    (E2 : α * t 0 0 1 + β * t 0 1 1 + γ * t 0 1 2 + mu * β * t 0 1 2 + lam * (α * t 0 1 2 + β * t 1 1 2) = 0)
    (E3 : α * t 0 1 1 + β * t 1 1 1 + γ * t 1 1 2 + 2 * mu * (α * t 0 1 2 + β * t 1 1 2) = 0)
    (s r : κ) :
    crossProductInProof_2 t ![α, β, γ] (s • ![1, 0, lam] + r • ![0, 1, mu]) (s • ![1, 0, lam] + r • ![0, 1, mu]) = 0 := by
  unfold crossProductInProof_2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hValueEqZero_57, hValueEqZero_63, hValueEqZero_38, hValueEqZero_50]
  linear_combination s ^ 2 * E1Impl + 2 * s * r * E2 + r ^ 2 * E3

theorem lamIdentity_71 (t : Fin 3 → Fin 3 → Fin 3 → κ) (hd : t 0 0 0 ≠ 0)
    (hBC : t 0 1 2 ≠ 0 ∨ t 1 1 2 ≠ 0) :
    ∃ α β γ lam mu : κ, (α ≠ 0 ∨ β ≠ 0) ∧
      α * t 0 0 0 + β * t 0 0 1 + 2 * lam * β * t 0 1 2 = 0 ∧
      α * t 0 0 1 + β * t 0 1 1 + γ * t 0 1 2 + mu * β * t 0 1 2 + lam * (α * t 0 1 2 + β * t 1 1 2) = 0 ∧
      α * t 0 1 1 + β * t 1 1 1 + γ * t 1 1 2 + 2 * mu * (α * t 0 1 2 + β * t 1 1 2) = 0 := by
  by_cases hB : t 0 1 2 = 0
  · have hC : t 1 1 2 ≠ 0 := hBC.resolve_left (fun h => h hB)
    refine ⟨-t 0 0 1, t 0 0 0, -((-t 0 0 1) * t 0 1 1 + t 0 0 0 * t 1 1 1) / t 1 1 2,
      -((-t 0 0 1) * t 0 0 1 + t 0 0 0 * t 0 1 1) / (t 0 0 0 * t 1 1 2), 0, Or.inr hd, ?_, ?_, ?_⟩
    · rw [hB]; ring
    · rw [hB]; field_simp; ring
    · rw [hB]; field_simp; ring
  · set B := t 0 1 2 with hBdefImpl
    set C := t 1 1 2 with hCdef
    set α : κ := (1 - C) / (2 * B) with hα
    have realInProof_99 : 2 * α * B + C = 1 := by rw [hα]; field_simp; ring
    set lam : κ := -(α * t 0 0 0 + t 0 0 1) / (2 * B) with hlam
    set r2 : κ := -(α * t 0 0 1 + t 0 1 1 + lam * (α * B + C)) with hr2Impl
    set addBound : κ := -(α * t 0 1 1 + t 1 1 1) with hr3Impl
    set mu : κ := addBound - C * r2 / B with hmuImpl
    refine ⟨α, 1, r2 / B - mu, lam, mu, Or.inr one_ne_zero, ?_, ?_, ?_⟩
    · rw [hlam]; field_simp; ring
    · have : (r2 / B - mu) * B + mu * B = r2 := by field_simp; ring
      linear_combination this + hr2Impl
    · have : (r2 / B - mu) * C + mu * (2 * α * B + 2 * C) = addBound := by
        rw [show 2 * α * B + 2 * C = 1 + C by linear_combination realInProof_99, hmuImpl]; field_simp; ring
      linear_combination this + hr3Impl

theorem addEqPow_49 (t : Fin 3 → Fin 3 → Fin 3 → κ) (hValueEqZero_57 : t 0 0 2 = 0) (hValueEqZero_63 : t 0 2 2 = 0)
    (hValueEqZero_38 : t 1 2 2 = 0) (hValueEqZero_50 : t 2 2 2 = 0) (hB : t 0 1 2 = 0) (hC : t 1 1 2 = 0)
    (x : Fin 3 → κ) (s r : κ) :
    crossProductInProof_2 t (s • ![x 0, x 1, 0] + r • ![0, 0, 1]) (s • ![x 0, x 1, 0] + r • ![0, 0, 1])
      (s • ![x 0, x 1, 0] + r • ![0, 0, 1]) = s ^ 3 * crossProductInProof_2 t x x x := by
  unfold crossProductInProof_2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hValueEqZero_57, hValueEqZero_63, hValueEqZero_38, hValueEqZero_50, hB, hC]
  ring
theorem crossProductNeZero (t : Fin 3 → Fin 3 → Fin 3 → κ)
    (hz : ∀ A : addSubmonoidInProof κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0)
    (hplImpl : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, crossProductInProof_2 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0)
    (p : Fin 3 → κ) (hp0 : p ≠ 0) (hp : ∀ u, crossProductInProof_2 t p p u = 0) :
    ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      (∀ s r : κ, crossProductInProof_2 t v (s • a + r • b) (s • a + r • b) = 0) ∧
      ∀ s r : κ, s • a + r • b ≠ 0 → crossProduct (s • a + r • b) p ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (funext h)
  have hn0Impl : (Pi.single j 1 : Fin 3 → κ) ≠ 0 := by
    intro h; have := congrFun h j; simp at this
  have hnp : (Pi.single j 1 : Fin 3 → κ) ⬝ᵥ p ≠ 0 := by
    rw [single_dotProduct]; simpa using hj
  obtain ⟨e1, hMulLeMulOfNonnegLeftIdentity_6, hne1, hQ⟩ := lIdentityDistinct t hz p (Pi.single j 1) hn0Impl false
  simp only [Bool.false_eq_true, ite_false] at hQ
  have hPowIdentity_9 : crossProduct e1 p ≠ 0 := by
    intro h
    have key : ((Pi.single j 1 : Fin 3 → κ) ⬝ᵥ p) • e1 = ((Pi.single j 1 : Fin 3 → κ) ⬝ᵥ e1) • p
        + crossProduct (Pi.single j 1) (crossProduct e1 p) := by
      ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
    rw [h, hne1, zero_smul, zero_add, map_zero] at key
    exact hMulLeMulOfNonnegLeftIdentity_6 ((smul_eq_zero.mp key).resolve_left hnp)
  obtain ⟨k, hk⟩ : ∃ k, crossProduct e1 p k ≠ 0 := by
    by_contra h
    push Not at h
    exact hPowIdentity_9 (funext h)
  set e2 : Fin 3 → κ := Pi.single k 1 with he2Impl
  have hD : crossProduct e1 e2 ⬝ᵥ p ≠ 0 := by
    have evalEqSuccAbove : ∀ u, crossProduct e1 u ⬝ᵥ p = -(crossProduct e1 p ⬝ᵥ u) := by
      intro u; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
    rw [evalEqSuccAbove, he2Impl, dotProduct_single, mul_one, neg_ne_zero]
    exact hk
  set t' : Fin 3 → Fin 3 → Fin 3 → κ :=
    fun i j k => crossProductInProof_2 t (![e1, e2, p] i) (![e1, e2, p] j) (![e1, e2, p] k) with ht'
  have hSubmoduleIdentity_9 : ∀ x y z, crossProductInProof_2 t (crossProductInProof_3 e1 e2 p x) (crossProductInProof_3 e1 e2 p y)
      (crossProductInProof_3 e1 e2 p z) = crossProductInProof_2 t' x y z :=
    fun x y z => unfoldAddApplyGt t e1 e2 p x y z
  have hValueEqZero_57 : t' 0 0 2 = 0 := by
    simp only [ht', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [unfoldEqInProof_22, unfoldEqInProof_70, unfoldEqInProof_22]; exact hQ
  have hValueEqZero_63 : t' 0 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [unfoldEqInProof_70, unfoldEqInProof_22]; exact hp e1
  have hValueEqZero_38 : t' 1 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [unfoldEqInProof_70, unfoldEqInProof_22]; exact hp e2
  have hValueEqZero_50 : t' 2 2 2 = 0 := by
    simp only [ht', Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    exact hp p
  clear_value t'
  have hLeadingCoeffIdentity : ∀ x y : Fin 3 → κ, crossProduct x y ≠ 0 →
      ∃ s r : κ, crossProductInProof_2 t' (s • x + r • y) (s • x + r • y) (s • x + r • y) ≠ 0 := by
    intro x y hxy
    obtain ⟨s, r, hsr⟩ := hplImpl (crossProductInProof_3 e1 e2 p x) (crossProductInProof_3 e1 e2 p y)
      (fun h => hxy (crossProductEqZero e1 e2 p x y hD h))
    refine ⟨s, r, ?_⟩
    rw [← hSubmoduleIdentity_9, addIdentity_1107]
    exact hsr
  have hd : t' 0 0 0 ≠ 0 := by
    intro h0
    have hc : crossProduct (![1, 0, 0] : Fin 3 → κ) ![0, 0, 1] ≠ 0 := by
      intro h; have := congrFun h 1; simp [cross_apply] at this
    obtain ⟨s, r, hsr⟩ := hLeadingCoeffIdentity _ _ hc
    apply hsr
    unfold crossProductInProof_2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hValueEqZero_57, hValueEqZero_63, hValueEqZero_38, hValueEqZero_50, h0]
    ring
  have hBC : t' 0 1 2 ≠ 0 ∨ t' 1 1 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hB, hC⟩ := hcon
    obtain ⟨u, hu0, hnuImpl, hFu⟩ := lIdentityDistinct t hz p (Pi.single j 1) hn0Impl true
    simp only [ite_true] at hFu
    obtain ⟨x, rfl⟩ := yIdentity_71 e1 e2 p hD u
    rw [hSubmoduleIdentity_9] at hFu
    have hMulNeZeroIffIdentity : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hx
      push Not at hx
      apply hu0
      have hu : crossProductInProof_3 e1 e2 p x = x 2 • p := by
        unfold crossProductInProof_3; rw [hx.1, hx.2]; simp
      rw [hu] at hnuImpl ⊢
      rw [dotProduct_smul, smul_eq_mul] at hnuImpl
      rw [(mul_eq_zero.mp hnuImpl).resolve_right hnp, zero_smul]
    have hc : crossProduct (![x 0, x 1, 0] : Fin 3 → κ) ![0, 0, 1] ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [cross_apply] at h0 h1
      rcases hMulNeZeroIffIdentity with h' | h'
      · exact h' h1
      · exact h' h0
    obtain ⟨s, r, hsr⟩ := hLeadingCoeffIdentity _ _ hc
    apply hsr
    rw [addEqPow_49 t' hValueEqZero_57 hValueEqZero_63 hValueEqZero_38 hValueEqZero_50 hB hC x s r, hFu, mul_zero]
  obtain ⟨α, β, γ, lam, mu, hαβ, E1Impl, E2, E3⟩ := lamIdentity_71 t' hd hBC
  have hp3 : p = crossProductInProof_3 e1 e2 p ![0, 0, 1] := by
    unfold crossProductInProof_3; simp
  refine ⟨crossProductInProof_3 e1 e2 p ![α, β, γ], crossProductInProof_3 e1 e2 p ![1, 0, lam],
    crossProductInProof_3 e1 e2 p ![0, 1, mu], ?_, ?_, ?_, ?_⟩
  · intro h
    have := xEqZero_54 e1 e2 p _ hD h
    rcases hαβ with h' | h'
    · exact h' (by simpa using congrFun this 0)
    · exact h' (by simpa using congrFun this 1)
  · intro h
    have := congrFun (crossProductEqZero e1 e2 p _ _ hD h) 2
    simp [cross_apply] at this
  · intro s r
    rw [← addIdentity_1107, hSubmoduleIdentity_9]
    exact lamEqZero_9 t' hValueEqZero_57 hValueEqZero_63 hValueEqZero_38 hValueEqZero_50 α β γ lam mu E1Impl E2 E3 s r
  · intro s r hNeInProof h
    apply hNeInProof
    rw [← addIdentity_1107] at h ⊢
    have h' : crossProduct (crossProductInProof_3 e1 e2 p (s • ![1, 0, lam] + r • ![0, 1, mu]))
        (crossProductInProof_3 e1 e2 p ![0, 0, 1]) = 0 := by rw [← hp3]; exact h
    have hc := crossProductEqZero e1 e2 p _ _ hD h'
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    simp [cross_apply] at h0 h1
    simp [h0, h1, crossProductInProof_3]

theorem evalIdentity_443 (n y : Fin 3 → κ) : eval y (natDegreeNeEval n) = n ⬝ᵥ y := by
  simp [natDegreeNeEval, dotProduct, map_sum]

theorem unfoldEqInProof_47 (t : Fin 3 → Fin 3 → Fin 3 → κ) (a b c : Fin 3 → κ) :
    crossProductInProof_2 t a b c = crossProductInProof_2 t c a b := by
  unfold crossProductInProof_2; ring

theorem isHomogeneousInProof_58 (n : Fin 3 → κ) : (natDegreeNeEval n).IsHomogeneous 1 := by
  unfold natDegreeNeEval
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_X κ i).C_mul (n i)

theorem evalNeZero_45 (hL : ElimIsHomogeneousCondition κ) (q : addSubmonoidInProof κ 2) (hq : Prime q) (hh : q.IsHomogeneous 3)
    (a b : Fin 3 → κ) (hab : crossProduct a b ≠ 0) : ∃ s r : κ, eval (s • a + r • b) q ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hdivImpl : natDegreeNeEval (crossProduct a b) ∣ q := ((hL.2 _ hab).2 q).2 a b rfl hcon
  have hlpImpl : Prime (natDegreeNeEval (crossProduct a b)) := (hL.2 _ hab).1
  have primrecInProof_91 := hlpImpl.associated_of_dvd hq hdivImpl
  obtain ⟨r, hr⟩ := primrecInProof_91.symm.dvd
  have hAlgebraMapNeZero : natDegreeNeEval (crossProduct a b) ≠ 0 := hlpImpl.ne_zero
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
    exact hAlgebraMapNeZero hr
  have h1 : (natDegreeNeEval (crossProduct a b)).totalDegree = 1 := (isHomogeneousInProof_58 _).totalDegree hAlgebraMapNeZero
  have h3 : q.totalDegree = 3 := hh.totalDegree hq.ne_zero
  have := congrArg MvPolynomial.totalDegree hr
  rw [totalDegree_mul_of_isDomain hq.ne_zero hr0, h1, h3] at this
  omega

theorem mvPolynomialEqSum_5 : SubringPrimeCondition_4 κ := by
  intro hL q hq hhom
  obtain ⟨t, hF, hP⟩ := evalIdentity_305 q hhom
  have hz : ∀ A : addSubmonoidInProof κ 2, eval 0 A = 0 → ∀ n : Fin 3 → κ, n ≠ 0 →
      ∃ y : Fin 3 → κ, y ≠ 0 ∧ n ⬝ᵥ y = 0 ∧ eval y A = 0 := by
    intro A hA n hn
    obtain ⟨y, hy0, hy1, hy2⟩ := ((hL.2 n hn).2 A).1 hA
    exact ⟨y, hy0, by rwa [evalIdentity_443] at hy1, hy2⟩
  have hplImpl : ∀ a b : Fin 3 → κ, crossProduct a b ≠ 0 →
      ∃ s r : κ, crossProductInProof_2 t (s • a + r • b) (s • a + r • b) (s • a + r • b) ≠ 0 := by
    intro a b hab
    obtain ⟨s, r, h⟩ := evalNeZero_45 hL q hq hhom a b hab
    refine ⟨s, r, fun h0 => h ?_⟩
    rw [hF, h0, zero_div]
  have key : ∃ v a b : Fin 3 → κ, v ≠ 0 ∧ crossProduct a b ≠ 0 ∧
      (∀ s r : κ, crossProductInProof_2 t v (s • a + r • b) (s • a + r • b) = 0) ∧
      ∀ s r : κ, s • a + r • b ≠ 0 →
        crossProductInProof_2 t (s • a + r • b) (s • a + r • b) (s • a + r • b) = 0 →
        ∃ u, crossProductInProof_2 t (s • a + r • b) (s • a + r • b) u ≠ 0 := by
    by_cases hs : ∃ p : Fin 3 → κ, p ≠ 0 ∧ ∀ u, crossProductInProof_2 t p p u = 0
    · obtain ⟨p, hp0, hp⟩ := hs
      obtain ⟨v, a, b, hvImpl, hab, hva, hmiss⟩ := crossProductNeZero t hz hplImpl p hp0 hp
      refine ⟨v, a, b, hvImpl, hab, hva, fun s r hNeInProof _ => ?_⟩
      by_contra h
      push Not at h
      exact hmiss s r hNeInProof (crossProductEqZero_2 t hplImpl p _ hp h)
    · push Not at hs
      obtain ⟨v, a, b, hvImpl, hab, hva⟩ := crossProductDistinct t hz
      exact ⟨v, a, b, hvImpl, hab, hva, fun s r hNeInProof _ => hs _ hNeInProof⟩
  obtain ⟨v, a, b, hvImpl, hab, hva, hsmImpl⟩ := key
  obtain ⟨w, hw⟩ := addEqZero_25 t a b hab (hplImpl a b hab) hsmImpl
  refine ⟨v, w, crossProduct a b, hvImpl, hab, ?_, ?_⟩
  · refine ((hL.2 _ hab).2 (mNePolynomial v q)).2 a b rfl (fun α β => ?_)
    rw [hP, unfoldEqInProof_47, hva, zero_div]
  · intro y hy1 hy2 hy3Impl
    rw [evalIdentity_443] at hy1
    obtain ⟨s, r, rfl⟩ := yEqAdd_2 a b y hab hy1
    apply hw s r
    · rw [hF] at hy3Impl
      linear_combination 6 * hy3Impl
    · rw [hP] at hy2
      linear_combination 2 * hy2
open Matrix in
theorem crossProductEqDet {R : Type} [CommRing R] (J : Matrix (Fin 3) (Fin 3) R) (x y : Fin 3 → R) :
    J *ᵥ (crossProduct (x ᵥ* J) (y ᵥ* J)) = J.det • crossProduct x y := by
  ext i
  fin_cases i <;>
    simp [cross_apply, Matrix.det_fin_three, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

theorem crossProductIsHomogeneous {x y : Fin 3 → addSubmonoidInProof κ 2} {e e' : ℕ} (hx : ∀ i, (x i).IsHomogeneous e)
    (hy : ∀ i, (y i).IsHomogeneous e') (i : Fin 3) : (crossProduct x y i).IsHomogeneous (e + e') := by
  fin_cases i <;> simp [cross_apply] <;> exact ((hx _).mul (hy _)).sub ((hx _).mul (hy _))

theorem aDvdU {A B u : addSubmonoidInProof κ 2} {e : ℕ} (hA : SubfieldWittVectorCondition A) (hB : SubfieldWittVectorCondition B) (hu : u.IsHomogeneous e)
    (he : e < B.totalDegree) (h : u ∈ Ideal.span {A, B}) : A ∣ u := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  have h1 : homogeneousComponent e u = u := by
    rw [homogeneousComponent_of_mem (m := e) hu]
    simp
  rw [← h1, ← hab, map_add]
  refine dvd_add (hA.aDvdHomogeneousComponent (dvd_mul_left _ _) e) ?_
  have h2 : homogeneousComponent e (b * B) = 0 := by
    by_contra h0
    obtain ⟨t, ht⟩ := hB.aDvdHomogeneousComponent (dvd_mul_left B b) e
    have ht0Impl : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      exact h0 ht
    have h3 := totalDegree_mul_of_isDomain hB.1 ht0Impl
    rw [← ht, (homogeneousComponent_isHomogeneous e _).totalDegree h0] at h3
    omega
  rw [h2]
  exact dvd_zero _

theorem cNePow_8 (f : FunctionFieldHeights.EncPrimrecCondition κ 2) (q : addSubmonoidInProof κ 2) (hq : q.IsHomogeneous 3) (hq0Impl : q ≠ 0)
    (h : q ^ (f.d - 1) ∣ f.arithmeticEqMvPolynomial) : ∃ c : κ, c ≠ 0 ∧ f.arithmeticEqMvPolynomial = C c * q ^ (f.d - 1) := by
  obtain ⟨g, hg⟩ := h
  have hj := f.valueNeZero_18
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hg
    exact hj hg
  have h1 := totalDegree_mul_of_isDomain (pow_ne_zero (f.d - 1) hq0Impl) hg0
  rw [← hg, f.isHomogeneousInProof_2.totalDegree hj, (hq.pow (f.d - 1)).totalDegree (pow_ne_zero _ hq0Impl)] at h1
  have h2 : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h2
  refine ⟨g.coeff 0, fun h0 => hg0 (by rw [h2, h0, C_0]), by rw [hg, mul_comm, ← h2]⟩


theorem neZeroEval : PolynomialMvPolynomialCondition_31 κ := by
  intro uniformPoints_272 uniformPoints_274 uniformPoints_276 hConjIdentity_3 uniformPoints_32 f q hd hq hq3 hfix
  obtain ⟨v, w, n, hvImpl, hn, hdivImpl, hBall_4⟩ := uniformPoints_32 q hq hq3
  obtain ⟨hl, hOneLeLog_2⟩ := uniformPoints_274.2 n hn
  have hq0Impl : q ≠ 0 := hq.ne_zero
  have hE : ¬ natDegreeNeEval n ∣ mNePolynomial w q := by
    intro h
    have h0 : eval 0 q = 0 := by
      rw [eval_zero, constantCoeff_eq]
      exact hq3.coeff_eq_zero (by simp)
    obtain ⟨y, hy0, hy1, hy2⟩ := (hOneLeLog_2 q).1 h0
    obtain ⟨r, hr⟩ := h
    exact hy0 (hBall_4 y hy1 (by rw [hr, eval_mul, hy1, zero_mul]) hy2)
  obtain ⟨c, hc⟩ := hfix
  obtain ⟨c', hValueNonneg_36, hc'⟩ := cNePow_8 f q hq3 hq0Impl ((hConjIdentity_3 2 f hd).1 q hq ⟨c, hc⟩)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at hc
    exact hq0Impl (f.injectivePull (by rw [hc, map_zero]))
  have hlinImpl : ∀ m : Fin 3 → κ, (natDegreeNeEval m : addSubmonoidInProof κ 2).IsHomogeneous 1 := fun m =>
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have fMembership : ∀ u : Fin 3 → κ, (mNePolynomial u q).IsHomogeneous 2 := fun u =>
    IsHomogeneous.sum _ _ _ fun i _ => (hq3.pderiv (i := i)).C_mul _
  have hw0 : mNePolynomial w q ≠ 0 := fun h => hE (h ▸ dvd_zero _)
  have hPowLeJ_6 : ∀ x : κ, f.pull (C x) = C x := fun x => (f.pull).commutes x
  have logHeightLeFinrank : ∀ (y : Fin 3 → κ) (A : addSubmonoidInProof κ 2), eval y (f.pull A) = eval (f.eNNRealIdentity y) A := fun y A => by
    simpa using f.aevalIdentity_22 y A
  obtain ⟨J, hJImpl⟩ : ∃ J : Matrix (Fin 3) (Fin 3) (addSubmonoidInProof κ 2), J = Matrix.of fun i j => pderiv j (f.F i) := ⟨_, rfl⟩
  have hjacImpl : f.arithmeticEqMvPolynomial = J.det := by rw [hJImpl]; rfl
  have hPderivIdentity_6 : ∀ i j, J i j = pderiv j (f.F i) := fun i j => by rw [hJImpl]; rfl
  obtain ⟨G, hG⟩ : ∃ G : Fin 3 → addSubmonoidInProof κ 2, G = fun i => f.pull (pderiv i q) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 3 → addSubmonoidInProof κ 2, Q = fun i => pderiv i q := ⟨_, rfl⟩
  obtain ⟨maxInProof_6, hmC⟩ : ∃ maxInProof_6 : Fin 3 → addSubmonoidInProof κ 2, maxInProof_6 = fun i => C (crossProduct v w i) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → addSubmonoidInProof κ 2, a = crossProduct (Matrix.vecMul maxInProof_6 J) Q := ⟨_, rfl⟩
  have hGLeJ : Matrix.vecMul G J = (C (c * f.d) * q ^ (f.d - 1)) • Q := by
    ext j
    have h1 := f.pderivEqPull q j
    rw [hc] at h1
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, hG, hQ, hPderivIdentity_6]
    rw [← h1, pderiv_C_mul, Derivation.leibniz_pow, map_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
    ring_nf
  have hkeyImpl : (C (c * f.d) * q ^ (f.d - 1)) • Matrix.mulVec J a = J.det • crossProduct maxInProof_6 G := by
    have h1 := crossProductEqDet J maxInProof_6 G
    rw [hGLeJ, map_smul, Matrix.mulVec_smul] at h1
    rw [ha]
    exact h1
  have hpp : ∀ u : Fin 3 → κ, f.pull (mNePolynomial u q) = ∑ i, C (u i) * G i := fun u => by
    simp [mNePolynomial, map_sum, map_mul, hPowLeJ_6, hG]
  have hcomp : ∀ k, crossProduct maxInProof_6 G k = C (w k) * f.pull (mNePolynomial v q) - C (v k) * f.pull (mNePolynomial w q) := by
    intro k
    rw [hpp, hpp]
    fin_cases k <;> simp [cross_apply, hmC, Fin.sum_univ_three] <;> ring
  have hA0Impl : f.pull (natDegreeNeEval n) ≠ 0 := (map_ne_zero_iff _ f.injectivePull).2 hl.ne_zero
  have hA := SubfieldWittVectorCondition.totalDegreeEqM (f.pullIsHomogeneous (hlinImpl n)) hA0Impl
  have hB := SubfieldWittVectorCondition.totalDegreeEqM (f.pullIsHomogeneous (fMembership w)) ((map_ne_zero_iff _ f.injectivePull).2 hw0)
  have hQf := SubfieldWittVectorCondition.totalDegreeEqM hq3 hq0Impl
  have hPullEqBy_4 : EvalAddSubmonoidCondition (f.pull (natDegreeNeEval n)) (f.pull (mNePolynomial w q)) q := by
    intro y h1 h2 h3
    apply f.hYEqZero y
    have h4 : f.eNNRealIdentity y = 0 := hBall_4 _ (by rw [← logHeightLeFinrank]; exact h1) (by rw [← logHeightLeFinrank]; exact h2)
      (by rw [← logHeightLeFinrank, hc, eval_mul, eval_pow, h3, zero_pow (by have := f.d_pos; omega), mul_zero])
    intro i
    have h5 := congrFun h4 i
    simpa [EncPrimrecCondition.eNNRealIdentity] using h5
  have hIdealIdentity_92 : ∀ X, f.pull (natDegreeNeEval n) ∣ X → X ∈ Ideal.span {f.pull (natDegreeNeEval n), f.pull (mNePolynomial w q)} :=
    fun X ⟨r, hr⟩ => Ideal.mem_span_pair.2 ⟨r, 0, by rw [hr]; ring⟩
  have hPv : f.pull (natDegreeNeEval n) ∣ f.pull (mNePolynomial v q) := map_dvd f.pull hdivImpl
  have hXI : ∀ k, crossProduct maxInProof_6 G k ∈ Ideal.span {f.pull (natDegreeNeEval n), f.pull (mNePolynomial w q)} := fun k => by
    rw [hcomp k]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (hIdealIdentity_92 _ hPv))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  have hdetImpl : J.det ≠ 0 := hjacImpl ▸ f.valueNeZero_18
  have hsa : ∀ i, (C (c * f.d) * q ^ (f.d - 1)) * a i ∈ Ideal.span {f.pull (natDegreeNeEval n), f.pull (mNePolynomial w q)} := by
    intro i
    have h1 := congrArg (fun x => Matrix.mulVec (Matrix.adjugate J) x) hkeyImpl
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h1
    have h2 := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    have h3 : (C (c * f.d) * q ^ (f.d - 1)) * a i = Matrix.mulVec (Matrix.adjugate J) (crossProduct maxInProof_6 G) i :=
      mul_left_cancel₀ hdetImpl (by rw [← h2]; ring)
    rw [h3]
    simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hXI k)
  have hIsLocalRingEqIdeal : ∀ j, (Matrix.vecMul maxInProof_6 J j).IsHomogeneous (f.d - 1) := fun j => by
    simp only [Matrix.vecMul, dotProduct, hmC, hPderivIdentity_6]
    exact IsHomogeneous.sum _ _ _ fun i _ => ((f.hom i).pderiv).C_mul _
  have multinomialInProof_2 : ∀ j, (Q j).IsHomogeneous 2 := fun j => by
    rw [hQ]
    exact hq3.pderiv
  have integerInProof_19 : ∀ i, (C (c * f.d) * a i).IsHomogeneous ((f.d - 1) + 2) := fun i => by
    rw [ha]
    exact (crossProductIsHomogeneous hIsLocalRingEqIdeal multinomialInProof_2 i).C_mul _
  have hAa : ∀ i, f.pull (natDegreeNeEval n) ∣ C (c * f.d) * a i := fun i =>
    aDvdU hA.1 hB.1 (integerInProof_19 i) (by rw [hB.2]; omega)
      (uniformPoints_276 _ _ q _ (f.d - 1) hA.1 hB.1 hQf.1 (by rw [hA.2]; have := f.d_pos; omega)
        (by rw [hB.2]; have := f.d_pos; omega) (by rw [hQf.2]; omega) hPullEqBy_4
        (by rw [show q ^ (f.d - 1) * (C (c * f.d) * a i) = (C (c * f.d) * q ^ (f.d - 1)) * a i by ring]
            exact hsa i))
  have hYMembership : ¬ IsUnit (f.pull (natDegreeNeEval n)) := fun hu => by
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have h := hA.2
    rw [hr, totalDegree_C] at h
    omega
  obtain ⟨p, hpi, hCoeffMemComap⟩ := WfDvdMonoid.exists_irreducible_factor hYMembership hA0Impl
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.1 hpi
  have hInrEqEval : ∀ k, C (c * f.d) * Matrix.mulVec J a k = C c' * crossProduct maxInProof_6 G k := by
    intro k
    have h1 := congrFun hkeyImpl k
    simp only [Pi.smul_apply, smul_eq_mul, ← hjacImpl, hc'] at h1
    apply mul_left_cancel₀ (pow_ne_zero (f.d - 1) hq0Impl)
    linear_combination h1
  have hMatrixIdentity_204 : ∀ k, p ∣ C (c * f.d) * Matrix.mulVec J a k := fun k => by
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.dvd_sum fun i _ => by
      rw [mul_left_comm]
      exact dvd_mul_of_dvd_right (hCoeffMemComap.trans (hAa i)) _
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hvImpl
  have hpB : p ∣ f.pull (mNePolynomial w q) := by
    have h1 := hMatrixIdentity_204 k
    rw [hInrEqEval k, hcomp k] at h1
    have h2 := (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 hValueNonneg_36).map C)).1 h1
    have h3 : p ∣ C (v k) * f.pull (mNePolynomial w q) := by
      have h4 := dvd_sub (dvd_mul_of_dvd_right (hCoeffMemComap.trans hPv) (C (w k))) h2
      rwa [sub_sub_cancel] at h4
    exact (IsUnit.dvd_mul_left ((isUnit_iff_ne_zero.2 hk).map C)).1 h3
  obtain ⟨q', hq', hiff⟩ := uniformPoints_272 2 f p hp
  have h1 : q' ∣ natDegreeNeEval n := (hiff _).1 hCoeffMemComap
  have h2 : q' ∣ mNePolynomial w q := (hiff _).1 hpB
  exact hE ((hq'.associated_of_dvd hl h1).symm.dvd.trans h2)
theorem crossProductInProof : SubringPrimeCondition_6 κ := neZeroEval isRelPrimeBind aevalNeIdeal (notAlgebraicIndependent_4 aevalNeIdeal) (powDivisibilitySubmoduleMatrix isRelPrimeBind) (mvPolynomialEqSum_5 aevalNeIdeal)

end ProjectiveDynamics.SubgroupZModCondition
