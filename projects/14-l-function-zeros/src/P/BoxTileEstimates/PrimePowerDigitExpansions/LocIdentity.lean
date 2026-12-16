module
public import P.BoxTileEstimates.PrimePowerDigitExpansions.Small

@[expose] public section

open scoped BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

namespace PrimesSubmoduleZModTopData
variable (L : PrimesSubmoduleZModTopData)

private def zModSubmodule_6 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.submoduleInProof_18 k)) : ℕ → ℤ
  | 0 => t
  | j + 1 => (((((y (L.n - (j + 1))).val : ℕ) : ℤ) + (L.q₀ : ℤ) * zModSubmodule_6 t y j : ℤ) :
      ZMod (L.submoduleInProof_18 (L.n - (j + 1)))).val

private theorem submoduleEqTop_28 (top : MixedSampleSpace → ℤ) (ω : MixedSampleSpace) (j : ℕ) :
    L.submoduleInProof_124 top j ω = L.zModSubmodule_6 (top ω) (fun k => L.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [submoduleInProof_124, zModSubmodule_6, ih, lieLeNorm]

private theorem succLeRflEq_2 (t : ℤ) {y y' : ∀ k : ℕ, ZMod (L.submoduleInProof_18 k)} {j : ℕ} (hj : j ≤ L.n)
    (h : ∀ m, L.n - j ≤ m → m < L.n → y m = y' m) : L.zModSubmodule_6 t y j = L.zModSubmodule_6 t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, L.n - j ≤ m → m < L.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [zModSubmodule_6, ih (by omega) h', h (L.n - (j + 1)) le_rfl (by omega)]

private theorem subEqZMod (t : ℤ) (y : ∀ k : ℕ, ZMod (L.submoduleInProof_18 k)) {k : ℕ} (hk : k < L.n) :
    L.zModSubmodule_6 t y (L.n - k) =
      (((((y k).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.zModSubmodule_6 t y (L.n - (k + 1)) : ℤ) : ZMod (L.submoduleInProof_18 k)).val := by
  obtain ⟨j, hj⟩ : ∃ j, L.n - k = j + 1 := ⟨L.n - k - 1, by omega⟩
  have hk' : k = L.n - (j + 1) := by omega
  have hj' : L.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

private theorem submoduleNonneg_10 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.submoduleInProof_18 k)) {k : ℕ} (hk : k < L.n) :
    0 ≤ L.zModSubmodule_6 t y (L.n - k) ∧ L.zModSubmodule_6 t y (L.n - k) < L.submoduleInProof_18 k := by
  rw [L.subEqZMod t y hk]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

private theorem zModIdentity_298 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.submoduleInProof_18 k)) {k : ℕ} (hk : k < L.n) :
    ((L.zModSubmodule_6 t y (L.n - k) : ℤ) : ZMod (L.submoduleInProof_18 k)) =
      y k + (L.q₀ : ZMod (L.submoduleInProof_18 k)) * ((L.zModSubmodule_6 t y (L.n - (k + 1)) : ℤ) : ZMod (L.submoduleInProof_18 k)) := by
  rw [L.subEqZMod t y hk]
  push_cast
  simp [ZMod.natCast_zmod_val]

private abbrev PlaceWithZeroCondition : Type :=
  ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod ((L.q₀ : ℕ) ^ L.b₀) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₁) × (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))

private def valueEqZero_11 (ω : MixedSampleSpace) : L.PlaceWithZeroCondition := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.unpairPair j ω, L.ZcImpl j ω))

private def zModSubmodule_7 (x : (k : Fin L.n) → ZMod (L.submoduleInProof_18 k)) : ∀ k : ℕ, ZMod (L.submoduleInProof_18 k) :=
  fun k => if h : k < L.n then x ⟨k, h⟩ else 0

private def existsMatrixTrace (t : L.PlaceWithZeroCondition) : L.PlaceWithZeroCondition :=
  ((fun k : Fin L.n => ((L.zModSubmodule_6 0 (L.zModSubmodule_7 t.1) (L.n - k) : ℤ) : ZMod (L.submoduleInProof_18 k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem injectiveInProof_125 : Function.Injective L.existsMatrixTrace := by
  rintro ⟨x, z, r, c⟩ ⟨x', z', r', c'⟩ h
  simp only [existsMatrixTrace, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin L.n, L.zModSubmodule_6 0 (L.zModSubmodule_7 x) (L.n - k) = L.zModSubmodule_6 0 (L.zModSubmodule_7 x') (L.n - k) := by
    intro k
    have e := congrFun hx k
    obtain ⟨h0, h1⟩ := L.submoduleNonneg_10 0 (L.zModSubmodule_7 x) k.2
    obtain ⟨h0Impl, h1Impl⟩ := L.submoduleNonneg_10 0 (L.zModSubmodule_7 x') k.2
    rw [ZMod.intCast_eq_intCast_iff'] at e
    rwa [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt h0Impl h1Impl] at e
  have keyImpl : ∀ k : Fin L.n,
      L.zModSubmodule_6 0 (L.zModSubmodule_7 x) (L.n - (k + 1)) = L.zModSubmodule_6 0 (L.zModSubmodule_7 x') (L.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < L.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : L.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [L.zModIdentity_298 0 (L.zModSubmodule_7 x) k.2, L.zModIdentity_298 0 (L.zModSubmodule_7 x') k.2, keyImpl k] at e
  have e' := add_right_cancel e
  simpa [zModSubmodule_7, k.2] using e'

private theorem smallIdentity (top : MixedSampleSpace → ℤ) {i : ℕ} (hi : i < L.n) (ω : MixedSampleSpace) :
    L.small top i ω =
      (((((L.X i ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small top (i + 1) ω : ℤ) : ZMod (L.submoduleInProof_18 i)).val := by
  simp only [small, L.submoduleEqTop_28]
  exact L.subEqZMod (top ω) (fun k => L.X k ω) hi

private theorem smallNonneg (top : MixedSampleSpace → ℤ) {i : ℕ} (hi : i < L.n) (ω : MixedSampleSpace) :
    0 ≤ L.small top i ω ∧ L.small top i ω < L.submoduleInProof_18 i := by
  simp only [small, L.submoduleEqTop_28]
  exact L.submoduleNonneg_10 _ _ hi

private theorem smallEqTop (top : MixedSampleSpace → ℤ) (ω : MixedSampleSpace) : L.small top L.n ω = top ω := by
  simp [small, submoduleInProof_124]

private theorem smallIdentity_6 (ω : MixedSampleSpace) : ∀ d k, L.n - k = d → k ≤ L.n →
    (∀ i, k ≤ i → i < L.n →
      L.small (lieLeNorm L.R) i ω = lieLeNorm (L.X i) ω + (L.q₀ : ℤ) * L.small (lieLeNorm L.R) (i + 1) ω) →
    L.small (fun _ => 0) k ω + (L.q₀ : ℤ) ^ (L.n - k) * lieLeNorm L.R ω = L.small (lieLeNorm L.R) k ω ∧
      0 ≤ L.small (fun _ => 0) k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have hknImpl : k = L.n := by omega
    subst hknImpl
    simp [smallEqTop]
  | succ d ih =>
    intro k hd hk hno
    have hknImpl : k < L.n := by omega
    obtain ⟨h1, h2⟩ := ih (k + 1) (by omega) (by omega) (fun i hi1 hi2Impl => hno i (by omega) hi2Impl)
    have hw := hno k le_rfl hknImpl
    obtain ⟨-, hDepth⟩ := L.smallNonneg (lieLeNorm L.R) hknImpl ω
    have hR : 0 ≤ lieLeNorm L.R ω := by unfold lieLeNorm; positivity
    have hpowImpl : (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) * (L.q₀ : ℤ) ^ (L.n - (k + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have ha0 : 0 ≤ (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) h2)
    have haR : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω +
        (L.q₀ : ℤ) ^ (L.n - k) * lieLeNorm L.R ω = L.small (lieLeNorm L.R) k ω := by
      rw [hw, hpowImpl, ← h1]
      simp only [lieLeNorm]
      ring
    have hq : 0 ≤ (L.q₀ : ℤ) ^ (L.n - k) * lieLeNorm L.R ω := mul_nonneg (by positivity) hR
    have halt : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω < L.submoduleInProof_18 k := by
      linarith
    have hs0 : L.small (fun _ => 0) k ω =
        (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω := by
      rw [L.smallIdentity _ hknImpl, ZMod.val_intCast, Int.emod_eq_of_lt ha0 halt]
    rw [hs0]
    exact ⟨haR, ha0⟩

private theorem unfoldMeasureRealMonoLe_3 {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem sumBound_3 (s : Finset ℕ) (A : ℕ → MixedSampleSpace → Prop) :
    eventProbability (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, eventProbability (A i) := by
  unfold eventProbability
  have e : {ω | ∃ i ∈ s, A i ω} = ⋃ i ∈ s, {ω | A i ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

private theorem submoduleBound_99 {i : ℕ} (hi : i + 1 < L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.submoduleInProof_18 (i + 1) : ℕ) : ℝ) * ((L.u : ℕ) : ℝ) ≤ ((L.submoduleInProof_18 i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [submoduleInProof_18, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  obtain ⟨t, ht⟩ : ∃ t, L.n - i - 1 = t + 1 := ⟨L.n - i - 2, by omega⟩
  have ht' : L.n - (i + 1) - 1 = t := by omega
  rw [ht, ht']
  nlinarith [L.oneLeB]

private theorem topIdentity_29 {i : ℕ} (hi : i + 1 = L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ * ((L.u : ℕ) : ℝ) ≤ ((L.submoduleInProof_18 i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [submoduleInProof_18, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  have h0 : L.n - i - 1 = 0 := by omega
  rw [h0]
  nlinarith [L.hAddBound_2, L.oneLeB]

private theorem smallIdentity_5 {i : ℕ} (hi : i < L.n) (ω : MixedSampleSpace) :
    L.small (lieLeNorm L.R) i ω = lieLeNorm (mvPolynomialPolynomial_2 (L.X i) (fun ω => (L.q₀ : ℤ) * L.small (lieLeNorm L.R) (i + 1) ω)) ω := by
  rw [L.smallIdentity _ hi]
  simp only [lieLeNorm, mvPolynomialPolynomial_2]
  congr 2
  push_cast
  simp [ZMod.natCast_zmod_val]

private theorem smallBound_5 {i : ℕ} (hi : i < L.n) :
    eventProbability (fun ω => L.small (lieLeNorm L.R) i ω ≠ lieLeNorm (L.X i) ω + (L.q₀ : ℤ) * L.small (lieLeNorm L.R) (i + 1) ω) ≤
      1 / ((L.u : ℕ) : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin L.n)
      (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))).prodCongr
      (Equiv.refl (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
        (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))).trans (Equiv.prodAssoc _ _ _)
  have hUe : IsUniformLocal fun ω => e (L.valueEqZero_11 ω) := ExportDependsOnTheory.submoduleIndep L.valuationIdentity_2 e
  obtain ⟨singleInProof_50, -, hind⟩ :=
    (indepIff (E := fun ω => (e (L.valueEqZero_11 ω)).1) (E' := fun ω => (e (L.valueEqZero_11 ω)).2)).mp hUe
  set V : MixedSampleSpace → ℤ := fun ω => (L.q₀ : ℤ) * L.small (lieLeNorm L.R) (i + 1) ω with hV
  have hF : IsDeterminedBy V (fun ω => (e (L.valueEqZero_11 ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : L.R ω = L.R ω' := h2
    simp only [hV]
    congr 1
    simp only [small, L.submoduleEqTop_28]
    rw [show lieLeNorm L.R ω = lieLeNorm L.R ω' by simp only [lieLeNorm, hR]]
    apply L.succLeRflEq_2 _ (by omega)
    intro m hm1 hm2Impl
    exact congrFun h1 ⟨⟨m, hm2Impl⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have hSmall : IsUniformLocal (L.X i) := singleInProof_50
  have overIndep_2 : Indep (L.X i) V := hind.mono (fun _ _ h => h) hF
  have hpos : (0 : ℝ) < ((L.submoduleInProof_18 i : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have hu : (0 : ℝ) < ((L.u : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have logHeightLeFinrank : (fun ω => L.small (lieLeNorm L.R) i ω ≠ lieLeNorm (L.X i) ω + (L.q₀ : ℤ) * L.small (lieLeNorm L.R) (i + 1) ω) =
      fun ω => lieLeNorm (mvPolynomialPolynomial_2 (L.X i) V) ω ≠ lieLeNorm (L.X i) ω + V ω := by
    funext ω
    rw [L.smallIdentity_5 hi ω]
  rw [logHeightLeFinrank]
  rcases Nat.lt_or_ge (i + 1) L.n with hlt | hgeImpl
  · have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.submoduleInProof_18 (i + 1) : ℕ) : ℝ) := by
      intro ω
      obtain ⟨h0, h1⟩ := L.smallNonneg (lieLeNorm L.R) hlt ω
      have h0Impl : (0 : ℝ) ≤ (L.small (lieLeNorm L.R) (i + 1) ω : ℝ) := by exact_mod_cast h0
      have h1Impl : (L.small (lieLeNorm L.R) (i + 1) ω : ℝ) ≤ ((L.submoduleInProof_18 (i + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
      simp only [hV]
      push_cast at h1Impl ⊢
      rw [abs_of_nonneg (mul_nonneg (by positivity) h0Impl)]
      exact mul_le_mul_of_nonneg_left h1Impl (by positivity)
    refine (submoduleZModLePow hSmall overIndep_2 hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.submoduleBound_99 hlt
  · have hinImpl : i + 1 = L.n := by omega
    have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      intro ω
      simp only [hV]
      rw [hinImpl, L.smallEqTop]
      have h0 : (0 : ℝ) ≤ (lieLeNorm L.R ω : ℝ) := by unfold lieLeNorm; positivity
      have h1 : (lieLeNorm L.R ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
        unfold lieLeNorm
        have := ZMod.val_lt (L.R ω)
        exact_mod_cast this.le
      push_cast
      rw [abs_of_nonneg (mul_nonneg (by positivity) h0)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine (submoduleZModLePow hSmall overIndep_2 hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.topIdentity_29 hinImpl

theorem locIdentity_10 : ∃ γ : mixedRenamingGroup,
    (∀ k < L.n, moveVar γ (L.X k) = submoduleInProof_2 (L.submoduleInProof_18 k) (L.small (fun _ => 0) k)) ∧ moveVar γ L.R = L.R ∧
      moveVar γ L.Z = L.Z ∧ (∀ j < L.N, moveVar γ (L.unpairPair j) = L.unpairPair j ∧ moveVar γ (L.ZcImpl j) = L.ZcImpl j) ∧
      ∀ k < L.n, eventProbability (fun ω => lieLeNorm (moveVar γ (mvPolynomialPolynomial_2 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lieLeNorm L.R ω)) ω ≠
        L.small (lieLeNorm L.R) k ω) ≤ L.n / (L.u : ℝ) := by
  classical
  let e : L.PlaceWithZeroCondition ≃ L.PlaceWithZeroCondition := Equiv.ofBijective L.existsMatrixTrace L.injectiveInProof_125.bijective_of_finite
  have hU : IsUniformLocal fun ω => e (L.valueEqZero_11 ω) := ExportDependsOnTheory.submoduleIndep L.valuationIdentity_2 e
  obtain ⟨γ, hγ⟩ := conj' L.valuationIdentity_2.1 hU.1 (ExportDependsOnTheory.bothInProof L.valuationIdentity_2 hU)
  have hc : ∀ ω, L.valueEqZero_11 (γ.1.symm ω) = L.existsMatrixTrace (L.valueEqZero_11 ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < L.n, moveVar γ (L.X k) = submoduleInProof_2 (L.submoduleInProof_18 k) (L.small (fun _ => 0) k) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : L.PlaceWithZeroCondition => t.1 ⟨k, hk⟩) (hc ω)
    change L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.submoduleInProof_18 k))
    refine h1.trans ?_
    change ((L.zModSubmodule_6 0 (L.zModSubmodule_7 (fun k : Fin L.n => L.X k ω)) (L.n - k) : ℤ) : ZMod (L.submoduleInProof_18 k)) = _
    congr 1
    simp only [small, L.submoduleEqTop_28]
    exact L.succLeRflEq_2 0 (by omega) (fun m _ hm2Impl => by simp [zModSubmodule_7, hm2Impl])
  have hR : moveVar γ L.R = L.R := funext fun ω => congrArg (fun t : L.PlaceWithZeroCondition => t.2.2.1) (hc ω)
  have hZImpl : moveVar γ L.Z = L.Z := funext fun ω => congrArg (fun t : L.PlaceWithZeroCondition => t.2.1) (hc ω)
  have hcop : ∀ j < L.N, moveVar γ (L.unpairPair j) = L.unpairPair j ∧ moveVar γ (L.ZcImpl j) = L.ZcImpl j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : L.PlaceWithZeroCondition => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : L.PlaceWithZeroCondition => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  refine ⟨γ, hX, hR, hZImpl, hcop, ?_⟩
  intro k hk
  have hgood : ∀ ω, (∀ i, k ≤ i → i < L.n →
      L.small (lieLeNorm L.R) i ω = lieLeNorm (L.X i) ω + (L.q₀ : ℤ) * L.small (lieLeNorm L.R) (i + 1) ω) →
      lieLeNorm (moveVar γ (mvPolynomialPolynomial_2 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lieLeNorm L.R ω)) ω = L.small (lieLeNorm L.R) k ω := by
    intro ω hno
    obtain ⟨h1, -⟩ := L.smallIdentity_6 ω (L.n - k) k rfl hk.le hno
    have hBoundedDegreeIdentity : L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.submoduleInProof_18 k)) :=
      congrFun (hX k hk) ω
    have hMulLeMax : L.R (γ.1.symm ω) = L.R ω := congrFun hR ω
    obtain ⟨hValuePos_42, hLocBoundIdentity⟩ := L.smallNonneg (lieLeNorm L.R) hk ω
    change ((((L.X k (γ.1.symm ω) +
      (((L.q₀ : ℤ) ^ (L.n - k) * lieLeNorm L.R (γ.1.symm ω) : ℤ) : ZMod (L.submoduleInProof_18 k))).val : ℕ) : ℤ)) = _
    rw [hBoundedDegreeIdentity, show lieLeNorm L.R (γ.1.symm ω) = lieLeNorm L.R ω by simp only [lieLeNorm, hMulLeMax], ← Int.cast_add, h1,
      ZMod.val_intCast, Int.emod_eq_of_lt hValuePos_42 hLocBoundIdentity]
  calc eventProbability (fun ω => lieLeNorm (moveVar γ (mvPolynomialPolynomial_2 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lieLeNorm L.R ω)) ω ≠
        L.small (lieLeNorm L.R) k ω)
      ≤ eventProbability (fun ω => ∃ i ∈ Finset.Ico k L.n,
          L.small (lieLeNorm L.R) i ω ≠ lieLeNorm (L.X i) ω + (L.q₀ : ℤ) * L.small (lieLeNorm L.R) (i + 1) ω) := by
        apply unfoldMeasureRealMonoLe_3
        intro ω hω
        by_contra hno
        push_neg at hno
        exact hω (hgood ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k L.n, eventProbability (fun ω =>
          L.small (lieLeNorm L.R) i ω ≠ lieLeNorm (L.X i) ω + (L.q₀ : ℤ) * L.small (lieLeNorm L.R) (i + 1) ω) :=
        sumBound_3 _ _
    _ ≤ ∑ i ∈ Finset.Ico k L.n, 1 / ((L.u : ℕ) : ℝ) :=
        Finset.sum_le_sum fun i hi => L.smallBound_5 (Finset.mem_Ico.mp hi).2
    _ ≤ L.n / (L.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le _ _

end PrimesSubmoduleZModTopData
end ZeroFreeHalfPlane
