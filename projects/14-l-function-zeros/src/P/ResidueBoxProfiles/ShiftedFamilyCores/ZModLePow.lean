module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.PairRev
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.NormLeBoundedContinuousFunction
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.ScaleParameters.ZModLeSubmodule

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Pair

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem sumBound_4 {ι : Type} (s : Finset ι) (B : ι → MixedSampleSpace → Prop) :
    eventProbability (fun o => ∃ i ∈ s, B i o) ≤ ∑ i ∈ s, eventProbability (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    exact le_of_eq (ExportDependsOnTheory.valueEqZero_26 fun _ h => h)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := B a) (C := fun o => ∃ i ∈ s, B i o) ?_).trans (add_le_add le_rfl ih)
    intro o h1 h2 h3
    obtain ⟨i, hi, hb⟩ := h3
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h1 hb
    · exact h2 ⟨i, hi, hb⟩

theorem zModLePow_3 {m : ℕ} [NeZero m] (X : MixedSampleSpace → ∀ α, ZMod (Q' α)) (A : MixedSampleSpace → ∀ α, ZMod (Q α))
    (eqvInProof_52 : IsUniformLocal (pairVariables X A)) (E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod m) (hE : IsUniformLocal E) {t : ℝ}
    (hEX : ∀ α, eventProbability (fun o => E o α ≠ submoduleInProof_2 m (lieLeNorm fun o' => X o' α) o) ≤ t) :
    ∃ E₁ : MixedSampleSpace → Φ × Fin (r + 1) → ZMod m, IsUniformLocal (pairVariables E₁ A) ∧
      (∀ α, eventProbability (fun o => E₁ o α ≠ E o α) ≤ 2 * Fintype.card (Φ × Fin (r + 1)) * t) ∧
      ∀ α, eventProbability (fun o => E₁ o α ≠ submoduleInProof_2 m (lieLeNorm fun o' => X o' α) o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := by
  classical
  obtain ⟨-, hA, hIndepIff_26⟩ := indepIff.1 eqvInProof_52
  set V : MixedSampleSpace → Φ × Fin (r + 1) → ZMod m := fun o α => submoduleInProof_2 m (lieLeNorm fun o' => X o' α) o with hVdef
  have hV : IsDeterminedBy V X := fun ω ω' h => by
    funext α
    simp only [hVdef, submoduleInProof_2, lieLeNorm, h]
  obtain ⟨E₁, hCoeffMemExpBound, hind, hpr⟩ := ENNRealIsDenseTheory.existsSubmoduleZMod hIndepIff_26 hV hE
  have hIndepIdentity_75 : Indep E₁ A := AbsSubLeExpectEqSumDivCardTheory.indepInProof_3 hind (ExportDependsOnTheory.submoduleInjective E₁ X)
  have hunion : eventProbability (fun o => E o ≠ V o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := by
    calc eventProbability (fun o => E o ≠ V o) ≤ eventProbability (fun o => ∃ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), E o α ≠ V o α) :=
          AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o h => by
            by_contra hc
            push Not at hc
            exact h (funext fun α => hc α (Finset.mem_univ _))
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), eventProbability (fun o => E o α ≠ V o α) := sumBound_4 _ _
      _ ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), t := Finset.sum_le_sum fun α _ => hEX α
      _ = Fintype.card (Φ × Fin (r + 1)) * t := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : eventProbability (fun o => E₁ o ≠ V o) ≤ Fintype.card (Φ × Fin (r + 1)) * t := hpr.trans hunion
  refine ⟨E₁, indepIff.2 ⟨hCoeffMemExpBound, hA, hIndepIdentity_75⟩, fun α => ?_, fun α => ?_⟩
  · refine (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun o => E₁ o ≠ V o) (C := fun o => E o ≠ V o) ?_).trans ?_
    · intro o hb hc ha
      push Not at hb hc
      exact ha (by rw [hb, hc])
    · linarith
  · refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe (B := fun o => E₁ o ≠ V o) fun o h h' => h ?_) h1
    rw [h']

private theorem matrixEqOne_9 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (matrixInProof_53 r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [matrixInProof_53]
  · intro i j hij
    simp [matrixInProof_53, Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]

private theorem injectiveAevalIdentity {R : Type*} [CommRing R] {r : ℕ} (s : R) :
    Function.Injective (aevalIdentity_6 (r := r) s) := by
  intro x y h
  have hu : IsUnit (matrixInProof_53 r s).det := by rw [matrixEqOne_9]; exact isUnit_one
  have h' := congrArg (fun z => ((matrixInProof_53 r s)⁻¹).mulVec z) h
  simp only [aevalIdentity_6, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] at h'
  exact h'

omit [Fintype Φ] [DecidableEq Φ] in
private theorem injectiveZMod_13 {m : ℕ} (v : SpecAlgebraicClosureCarrier) :
    Function.Injective (zMod_90 (Φ := Φ) (r := r) (m := m) v) := by
  intro x y h
  funext p
  cases v with
  | none =>
    have h1 := congrFun h (p.1, Fin.rev p.2)
    simpa [zMod_90] using h1
  | some u =>
    have hφ : (fun l => x (p.1, l)) = fun l => y (p.1, l) := by
      apply injectiveAevalIdentity (u : ZMod m)
      funext i
      exact congrFun h (p.1, i)
    exact congrFun hφ p.2

private def zMod_40 (m : ℕ) [NeZero m] (v : SpecAlgebraicClosureCarrier) :
    (Φ × Fin (r + 1) → ZMod m) ≃ (Φ × Fin (r + 1) → ZMod m) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (injectiveZMod_13 v))

theorem matrixZModZModGt {m : ℕ} [NeZero m] (v : SpecAlgebraicClosureCarrier) {Γ : Type} [Fintype Γ]
    {E₁ : MixedSampleSpace → Φ × Fin (r + 1) → ZMod m} {Z : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E₁ Z)) :
    IsUniformLocal (pairVariables (fun o => zMod_90 v (E₁ o)) Z) :=
  ExportDependsOnTheory.submoduleIndep h ((zMod_40 (Φ := Φ) (r := r) m v).prodCongr (Equiv.refl Γ))

private def boxZMod (m : ℕ) :
    ((Φ × Fin (r + 1) → ZMod m) × (∀ α, ZMod (Q α))) ≃ (∀ α : Φ × Fin (r + 1), ZMod m × ZMod (Q α)) where
  toFun q α := (q.1 α, q.2 α)
  invFun f := (fun α => (f α).1, fun α => (f α).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem submoduleIndepBoxZModGt {m : ℕ} [NeZero m] {F : MixedSampleSpace → Φ × Fin (r + 1) → ZMod m} {A : MixedSampleSpace → ∀ α, ZMod (Q α)}
    (h : IsUniformLocal (pairVariables F A)) :
    MutuallyIndependent (fun α => pairVariables (fun o => F o α) (fun o => A o α)) ∧
      ∀ α, IsUniformLocal (pairVariables (fun o => F o α) (fun o => A o α)) := by
  have hu := ExportDependsOnTheory.submoduleIndep h (boxZMod (Q := Q) m)
  have h2 := (iffCardSubmoduleIndep (E := fun α o => (F o α, A o α))).1 hu
  exact ⟨h2.2, h2.1⟩

omit [Fintype Φ] [DecidableEq Φ] in
private theorem zModIdentity_305 {m : ℕ} (v : SpecAlgebraicClosureCarrier) {e e' : Φ × Fin (r + 1) → ZMod m} (α : Φ × Fin (r + 1))
    (h : ∀ l, e (α.1, l) = e' (α.1, l)) : zMod_90 v e α = zMod_90 v e' α := by
  cases v with
  | none => exact h _
  | some u =>
    show aevalIdentity_6 (u : ZMod m) (fun l => e (α.1, l)) α.2 = aevalIdentity_6 (u : ZMod m) (fun l => e' (α.1, l)) α.2
    congr 1
    funext l
    exact h l

private theorem aevalIdentityIdentity_141 {m : ℕ} (u : ℤ) (x : Fin (r + 1) → ℤ) (i : Fin (r + 1)) :
    ((aevalIdentity_6 u x i : ℤ) : ZMod m) = aevalIdentity_6 (u : ZMod m) (fun l => (x l : ZMod m)) i := by
  simp only [aevalIdentity_6, Matrix.mulVec, dotProduct, matrixInProof_53]
  push_cast
  rfl

omit [Fintype Φ] [DecidableEq Φ] in
private theorem zModIdentity_280 {m : ℕ} (v : SpecAlgebraicClosureCarrier) (x : Φ × Fin (r + 1) → ℤ) (α : Φ × Fin (r + 1)) :
    zMod_90 v (fun β => (x β : ZMod m)) α = ((polynomialIdentityGt_2 v x α : ℤ) : ZMod m) := by
  cases v with
  | none => rfl
  | some u => exact (aevalIdentityIdentity_141 u (fun l => x (α.1, l)) α.2).symm

private theorem powBoundInProof_973 (l i : ℕ) : l.choose i * 2 ^ (l - i) ≤ 3 ^ l := by
  rcases le_or_gt i l with h | h
  · have e := add_pow (2 : ℕ) 1 l
    rw [show (2 : ℕ) + 1 = 3 by norm_num] at e
    rw [e]
    have hk : l - i ∈ Finset.range (l + 1) := Finset.mem_range.2 (by omega)
    refine le_trans ?_ (Finset.single_le_sum (fun k _ => Nat.zero_le _) hk)
    rw [one_pow, mul_one, Nat.choose_symm h, mul_comm, Nat.cast_id]
  · rw [Nat.choose_eq_zero_of_lt h, zero_mul]
    exact Nat.zero_le _

omit [Fintype Φ] [DecidableEq Φ] in
private theorem leTransOneLePow_4 (v : SpecAlgebraicClosureCarrier) (hvImpl : ∀ u : ℤ, v = some u → |u| ≤ 2) {q₀ : ℝ}
    (x : Φ × Fin (r + 1) → ℤ) (hx0 : ∀ β, 0 ≤ x β) (hx : ∀ β, (x β : ℝ) ≤ q₀) (α : Φ × Fin (r + 1)) :
    |(polynomialIdentityGt_2 v x α : ℝ)| ≤ (r + 1) * 3 ^ r * q₀ := by
  have hq₀ : 0 ≤ q₀ := le_trans (by exact_mod_cast hx0 α) (hx α)
  have h3 : (1 : ℝ) ≤ (r + 1) * 3 ^ r := by
    have : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
    nlinarith
  cases v with
  | none =>
    show |((x (α.1, Fin.rev α.2) : ℤ) : ℝ)| ≤ _
    rw [abs_of_nonneg (by exact_mod_cast hx0 _)]
    nlinarith [hx (α.1, Fin.rev α.2)]
  | some u =>
    have hu := hvImpl u rfl
    show |((aevalIdentity_6 u (fun l => x (α.1, l)) α.2 : ℤ) : ℝ)| ≤ _
    simp only [aevalIdentity_6, Matrix.mulVec, dotProduct, matrixInProof_53]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have htermImpl : ∀ l : Fin (r + 1),
        |(((l : ℕ).choose α.2 : ℕ) : ℝ) * (u : ℝ) ^ ((l : ℕ) - α.2) * (x (α.1, l) : ℝ)| ≤ 3 ^ r * q₀ := by
      intro l
      have hul : |(u : ℝ)| ≤ 2 := by exact_mod_cast hu
      have hc : (((l : ℕ).choose α.2 : ℕ) : ℝ) * 2 ^ ((l : ℕ) - α.2) ≤ 3 ^ r := by
        have h1 : (((l : ℕ).choose α.2 * 2 ^ ((l : ℕ) - α.2) : ℕ) : ℝ) ≤ ((3 ^ (l : ℕ) : ℕ) : ℝ) := by
          exact_mod_cast powBoundInProof_973 _ _
        push_cast at h1
        exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((l : ℕ).choose α.2 : ℕ) : ℝ)), abs_pow,
        abs_of_nonneg (by exact_mod_cast hx0 _ : (0 : ℝ) ≤ (x (α.1, l) : ℝ))]
      have hp : |(u : ℝ)| ^ ((l : ℕ) - α.2) ≤ 2 ^ ((l : ℕ) - α.2) := pow_le_pow_left₀ (abs_nonneg _) hul _
      have hcp : (((l : ℕ).choose α.2 : ℕ) : ℝ) * |(u : ℝ)| ^ ((l : ℕ) - α.2) ≤ 3 ^ r :=
        le_trans (mul_le_mul_of_nonneg_left hp (by positivity)) hc
      exact mul_le_mul hcp (hx _) (by exact_mod_cast hx0 _) (by positivity)
    calc ∑ l : Fin (r + 1), |(((l : ℕ).choose α.2 : ℕ) : ℝ) * (u : ℝ) ^ ((l : ℕ) - α.2) * (x (α.1, l) : ℝ)|
        ≤ ∑ _l : Fin (r + 1), 3 ^ r * q₀ := Finset.sum_le_sum fun l _ => htermImpl l
      _ = (r + 1) * 3 ^ r * q₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

theorem zModLePow_13 {m : ℕ} [NeZero m] (v : SpecAlgebraicClosureCarrier) (hvImpl : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (X : MixedSampleSpace → ∀ α, ZMod (Q' α)) (A : MixedSampleSpace → ∀ α, ZMod (Q α)) (eqvInProof_52 : IsUniformLocal (pairVariables X A))
    (E₁ : MixedSampleSpace → Φ × Fin (r + 1) → ZMod m) {s q₀ : ℝ} (hq₀ : ∀ β, (Q' β : ℝ) ≤ q₀)
    (hs : ∀ β, eventProbability (fun o => E₁ o β ≠ submoduleInProof_2 m (lieLeNorm fun o' => X o' β) o) ≤ s) (α : Φ × Fin (r + 1)) :
    eventProbability (fun o => zMod_90 v (E₁ o) α + submoduleInProof_2 m (lieLeNorm fun o' => A o' α) o ≠
             submoduleInProof_2 m (lieLeNorm fun o' => zMod_23 (A o') (polynomialIdentityGt_2 v (lift (X o'))) α) o) ≤
      (r + 1) * s + (r + 1) * 3 ^ r * q₀ / Q α := by
  classical
  obtain ⟨-, hA, hIndepIff_26⟩ := indepIff.1 eqvInProof_52
  have hPowEqDrop : IsUniformLocal fun o => A o α := ((iffCardSubmoduleIndep (E := fun β o => A o β)).1 hA).1 α
  set d : MixedSampleSpace → ℤ := fun o => polynomialIdentityGt_2 v (lift (X o)) α with hd
  have hI : Indep (fun o => A o α) d :=
    Indep.mono hIndepIff_26.symm (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [hd, h])
  have hb : ∀ o, |(d o : ℝ)| ≤ (r + 1) * 3 ^ r * q₀ := fun o =>
    leTransOneLePow_4 v hvImpl (lift (X o)) (fun β => Int.natCast_nonneg _) (fun β => by
      have h1 : ((X o β).val : ℝ) < Q' β := by exact_mod_cast ZMod.val_lt (X o β)
      simp only [lift, Int.cast_natCast]
      linarith [hq₀ β]) α
  have hw := ArithmeticProofFramework.ResidueGeometry.submoduleZModLePow hPowEqDrop hI hb
  have hrows : eventProbability (fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E₁ o (α.1, l) ≠ submoduleInProof_2 m (lieLeNorm fun o' => X o' (α.1, l)) o) ≤ (r + 1) * s := by
    refine (sumBound_4 _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => hs (α.1, l)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  refine (AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E₁ o (α.1, l) ≠ submoduleInProof_2 m (lieLeNorm fun o' => X o' (α.1, l)) o)
    (C := fun o => lieLeNorm (mvPolynomialPolynomial_2 (fun o => A o α) d) o ≠ lieLeNorm (fun o => A o α) o + d o) ?_).trans
    (add_le_add hrows ?_)
  · intro o hB hC hNeInProof
    apply hNeInProof
    push Not at hB hC
    have e1 : zMod_90 v (E₁ o) α = ((d o : ℤ) : ZMod m) := by
      rw [zModIdentity_305 v α (e' := fun β => (lift (X o) β : ZMod m)) fun l => hB l (Finset.mem_univ _)]
      exact zModIdentity_280 v _ α
    rw [e1]
    change (d o : ZMod m) + ((lieLeNorm (fun o => A o α) o : ℤ) : ZMod m) = ((lieLeNorm (mvPolynomialPolynomial_2 (fun o => A o α) d) o : ℤ) : ZMod m)
    rw [hC]
    push_cast
    ring
  · simpa [mul_div_assoc] using hw

end ArtinLSeries.Pair
