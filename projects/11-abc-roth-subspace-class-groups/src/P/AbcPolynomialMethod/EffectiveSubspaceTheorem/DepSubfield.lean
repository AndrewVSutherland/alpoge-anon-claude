import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeSupportCondition

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section Weight
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ}

private theorem cardMembership_6 {α : Type*} (t : Finset α) {γ : ℤ} {c : α → WittVector p S}
    (h : ∀ i ∈ t, WittVectorDegrees.AnalyticAtCondition Φ γ m (c i)) : WittVectorDegrees.AnalyticAtCondition Φ (t.card * γ) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]; exact WittVectorDegrees.AnalyticAtCondition.ackMembership
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self _ _)).mul
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).of_eqImpl (by push_cast; ring)

private theorem cardDet_2 {n : Type*} [Fintype n] [DecidableEq n] {γ : ℤ}
    (M : Matrix n n (WittVector p S))
    (h : ∀ i j, WittVectorDegrees.AnalyticAtCondition Φ γ m (M i j)) : WittVectorDegrees.AnalyticAtCondition Φ (Fintype.card n * γ) m M.det := by
  rw [Matrix.det_apply]
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun σ _ => ?_
  have hp := cardMembership_6 (Φ := Φ) (m := m) Finset.univ fun i _ => h (σ i) i
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.existsCharZeroIsAlgClosed

private theorem wittVector_96 (k : ℕ) : WittVectorDegrees.AnalyticAtCondition Φ 0 m ((-1 : WittVector p S) ^ k) :=
  ((WittVectorDegrees.AnalyticAtCondition.ackMembership (p := p) (Φ := Φ) (m := m)).existsCharZeroIsAlgClosed.pow k).of_eqImpl (by simp)
end Weight

section SequenceOfBlowupsPullback_2
variable {N : ℕ}

private theorem injectiveInProof_120 (j : Fin N) : Function.Injective (inrCarrier j) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [inrCarrier] at h'
  ext
  split_ifs at h' <;> omega

private theorem iIdentity_9 {j i : Fin N} (h : i ≠ j) : ∃ i' : Fin (N - 1), inrCarrier j i' = i := by
  have h1 : i.1 ≠ j.1 := fun e => h (Fin.ext e)
  have := i.2
  have := j.2
  by_cases hl : i.1 < j.1
  · refine ⟨⟨i.1, by omega⟩, Fin.ext ?_⟩
    simp only [inrCarrier]
    split_ifs <;> omega
  · refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
    simp only [inrCarrier]
    split_ifs <;> omega

private theorem succAboveIdentity {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 1 - 1)) :
    inrCarrier j i = j.succAbove i := by
  have hi : i.1 < n := i.2
  ext
  simp only [inrCarrier, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all
end SequenceOfBlowupsPullback_2

private theorem matrixEqZero_107 {R : Type*} [CommRing R] {n : ℕ}
    (Y : Fin n → Fin (n + 1) → R) (b : Fin n) :
    ∑ i, Y b i * ((-1) ^ (i : ℕ) * Matrix.det (Matrix.of fun b' i' => Y b' (i.succAbove i'))) =
      0 := by
  have h0 : Matrix.det (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)) = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm
      (funext fun k => by simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ])
  rw [Matrix.det_succ_row_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)).submatrix Fin.succ
      i.succAbove =
      Matrix.of fun b' i' => Y b' (i.succAbove i') := by
    ext b' i'
    simp
  rw [hs]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring

section TruncCarrier
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)

private theorem depSubfield (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (aevalIdentity p (fun _ : ι => m + 1) K l) :=
  (depMembership_3 (p := p) (dep := fun _ : ι => m + 1) (K := K) (n := m + 1) Finset.univ l m).of_eqImpl
    (by simp)

omit [Fact p.Prime] in
private theorem monotoneDep : Monotone (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F :=
  WittVectorDegrees.monotoneMvPolynomial _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem aevalIdentityEqBottom (l : ι) :
    (aevalIdentity p (fun _ : ι => m + 1) K l).coeff 0 =
      X (⟨(l, 0), Nat.succ_pos m⟩ : elimInr fun _ : ι => m + 1) := by
  simp [aevalIdentity]
  rfl

private theorem depGtUniv_2 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
      (wittVector_44 p K m y j) :=
  ((wittVector_96 (j : ℕ)).mul (cardDet_2 _ fun _ _ => depSubfield p K m _)).of_eqImpl (by simp)

omit [Fintype ι] [DecidableEq ι] in
private theorem coeffEqMatrix {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    (wittVector_44 p K m y j).coeff 0 = (-1) ^ (j : ℕ) *
      Matrix.det (Matrix.of fun b i =>
        (aevalIdentity p (fun _ : ι => m + 1) K (y b (inrCarrier j i))).coeff 0) := by
  simp only [← WittVector.constantCoeff_apply, wittVector_44, map_mul, map_pow, map_neg, map_one,
      RingHom.map_det]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem grpOverEqCoeff [CharP K p] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    grpOver p (fun _ : ι => m + 1) K (mvPolynomialInProof_38 K y j) = (wittVector_44 p K m y j).coeff 0 ^ p ^ m := by
  rw [coeffEqMatrix, ← iterateFrobenius_def (p := p)]
  simp only [mvPolynomialInProof_38, map_mul, map_pow, map_neg, map_one, AlgHom.map_det, RingHom.map_det]
  congr 2
  ext b i
  simp [grpOver, iterateFrobenius_def]

omit [Fintype ι] [DecidableEq ι] in
private theorem aevalIdentityEqZero_11 {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j₀ : Fin N)
    (b : Fin (N - 1)) :
    ∑ i, (aevalIdentity p (fun _ : ι => m + 1) K (y b i)).coeff 0 * (wittVector_44 p K m y i).coeff 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := j₀.pos; omega⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (matrixEqZero_107 (fun b i => (aevalIdentity p (fun _ : ι => m + 1) K (y b i)).coeff 0) b)
  rw [coeffEqMatrix]
  simp only [succAboveIdentity]

omit [Fintype ι] [DecidableEq ι] in
private theorem coeffNeZero_17 {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) (j : Fin N) :
    (wittVector_44 p K m y j).coeff 0 ≠ 0 := by
  rw [coeffEqMatrix]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
  let f : Fin (N - 1) × Fin (N - 1) → elimInr fun _ : ι => m + 1 :=
    fun x => ⟨(y x.1 (inrCarrier j x.2), 0), Nat.succ_pos m⟩
  have hf : Function.Injective f := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    have h1 : y b (inrCarrier j i) = y b' (inrCarrier j i') :=
      congrArg (fun v : elimInr fun _ : ι => m + 1 => v.1.1) h
    have h2 : ((b, inrCarrier j i) : Fin (N - 1) × Fin N) = (b', inrCarrier j i') := hy h1
    simp only [Prod.mk.injEq] at h2 ⊢
    exact ⟨h2.1, injectiveInProof_120 j h2.2⟩
  have hd : Matrix.det (Matrix.of fun b i =>
      (aevalIdentity p (fun _ : ι => m + 1) K (y b (inrCarrier j i))).coeff 0) =
      rename f (Matrix.det (Matrix.mvPolynomialX (Fin (N - 1)) (Fin (N - 1)) K)) := by
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun b i => ?_
    rw [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
      rename_X, aevalIdentityEqBottom] <;> rfl
  rw [hd]
  exact fun h => Matrix.det_mvPolynomialX_ne_zero (Fin (N - 1)) K
    ((map_eq_zero_iff _ (rename_injective f hf)).1 h)

private theorem aevalIdentityIdentity_77 {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) {j₁ j : Fin N}
    (hj : j ≠ j₁) :
    ∃ c : Fin (N - 1) → WittVector p (idealMvPowerSeries K fun _ : ι => m + 1),
      (∀ b, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m
        (c b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * aevalIdentity p (fun _ : ι => m + 1) K (y b i) =
        if i = j then wittVector_44 p K m y j₁ else 0) ∧
      (∑ b, c b * aevalIdentity p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        -(wittVector_44 p K m y j).coeff 0 := by
  obtain ⟨j', hj'⟩ := iIdentity_9 hj
  let A : Matrix (Fin (N - 1)) (Fin (N - 1)) (WittVector p (idealMvPowerSeries K fun _ : ι => m + 1)) :=
    Matrix.of fun b i => aevalIdentity p (fun _ : ι => m + 1) K (y b (inrCarrier j₁ i))
  have hminImpl : wittVector_44 p K m y j₁ = (-1) ^ (j₁ : ℕ) * A.det := rfl
  have mulLeAdd : ∀ i, i ≠ j₁ →
      ∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * aevalIdentity p (fun _ : ι => m + 1) K (y b i) =
        if i = j then wittVector_44 p K m y j₁ else 0 := by
    intro i hi
    obtain ⟨i', rfl⟩ := iIdentity_9 hi
    have h := congrFun (congrFun (Matrix.adjugate_mul A) j') i'
    rw [Matrix.mul_apply] at h
    simp only [mul_assoc, ← Finset.mul_sum]
    change (-1) ^ (j₁ : ℕ) * ∑ b, A.adjugate j' b * A b i' = _
    rw [h, hminImpl, Matrix.smul_apply, Matrix.one_apply, ← hj']
    by_cases e : i' = j'
    · subst e
      simp
    · rw [if_neg (Ne.symm e), if_neg fun h' => e (injectiveInProof_120 j₁ h')]
      simp
  refine ⟨fun b => (-1) ^ (j₁ : ℕ) * A.adjugate j' b, fun b => ?_, mulLeAdd, ?_⟩
  · refine ((wittVector_96 (j₁ : ℕ)).mul ?_).of_eqImpl (zero_add _)
    rw [Matrix.adjugate_apply]
    refine (cardDet_2 (γ := 1) _ fun r s => ?_).of_eqImpl (by simp)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact WittVectorDegrees.AnalyticAtCondition.ackMembership.mono (monotoneDep p K m) zero_le_one
      · exact WittVectorDegrees.AnalyticAtCondition.aevalIff
    · exact depSubfield p K m _
  · have hcoordEach : ∀ i, i ≠ j₁ → ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (aevalIdentity p (fun _ : ι => m + 1) K (y b i)).coeff 0 =
          if i = j then (wittVector_44 p K m y j₁).coeff 0 else 0 := by
      intro i hi
      have h := congrArg WittVector.constantCoeff (mulLeAdd i hi)
      simp only [map_sum, map_mul, apply_ite WittVector.constantCoeff, map_zero] at h
      simp only [← WittVector.constantCoeff_apply, map_mul]
      exact h
    have hz :
        (∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * aevalIdentity p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
          (aevalIdentity p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply, map_sum, map_mul]
    have key : ∑ i, (∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (aevalIdentity p (fun _ : ι => m + 1) K (y b i)).coeff 0) * (wittVector_44 p K m y i).coeff 0 = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, aevalIdentityEqZero_11 p K m y j b, mul_zero]
    rw [Finset.sum_eq_add j₁ j hj.symm (fun i _ hi => by rw [hcoordEach i hi.1, if_neg hi.2, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ← hz,
      hcoordEach j hj, if_pos rfl] at key
    have e : (wittVector_44 p K m y j₁).coeff 0 *
        ((∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * aevalIdentity p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 +
          (wittVector_44 p K m y j).coeff 0) = 0 := by
      rw [← key]
      ring
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (coeffNeZero_17 p K m y hy j₁)
    · exact eq_neg_of_add_eq_zero_left h
end TruncCarrier

theorem depSubfield_8 : PrimeCharPCondition_127 := by
  intro p _ K _ _ ι _ _ N m y _ hy
  exact ⟨depSubfield p K m, depGtUniv_2 p K m y, grpOverEqCoeff p K m y,
    fun _ _ hj => aevalIdentityIdentity_77 p K m y hy hj⟩

end ExplicitBounds.SubspaceTheorem
