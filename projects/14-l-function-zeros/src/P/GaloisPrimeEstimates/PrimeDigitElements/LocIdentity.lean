module
public import P.GaloisPrimeEstimates.PrimeDigitElements.Small
public import P.GaloisPrimeEstimates.ResidueCoordinates.AddLeCard

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace BasisPrimesNeZeroData
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : BasisPrimesNeZeroData b c)

private def submoduleInProof_445 (t : 𝓞 L) (y : ∀ k : ℕ, expIdentity D (G.submoduleInProof_18 k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => lieLeNorm b (expIdentity_2 b (G.submoduleInProof_18 (G.n - (j + 1)))
      (lieLeNorm b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * submoduleInProof_445 t y j))

private theorem submoduleIdentity_144 (top : MixedSampleSpace → 𝓞 L) (ω : MixedSampleSpace) (j : ℕ) :
    G.submoduleInProof_124 top j ω = G.submoduleInProof_445 (top ω) (fun k => G.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [submoduleInProof_124, submoduleInProof_445, ih]

private theorem submoduleIdentity_112 (t : 𝓞 L) {y y' : ∀ k : ℕ, expIdentity D (G.submoduleInProof_18 k)} {j : ℕ} (hj : j ≤ G.n)
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m) : G.submoduleInProof_445 t y j = G.submoduleInProof_445 t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [submoduleInProof_445, ih (by omega) h', h (G.n - (j + 1)) le_rfl (by omega)]

private theorem submoduleIdentity_123 (t : 𝓞 L) (y : ∀ k : ℕ, expIdentity D (G.submoduleInProof_18 k)) {k : ℕ} (hk : k < G.n) :
    G.submoduleInProof_445 t y (G.n - k) =
      lieLeNorm b (expIdentity_2 b (G.submoduleInProof_18 k) (lieLeNorm b (y k) + G.π k * G.submoduleInProof_445 t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : k = G.n - (j + 1) := by omega
  have hj' : G.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

private theorem submoduleIdentity_192 (t : 𝓞 L) (y : ∀ k : ℕ, expIdentity D (G.submoduleInProof_18 k)) {k : ℕ} (hk : k < G.n) :
    expIdentity_2 b (G.submoduleInProof_18 k) (G.submoduleInProof_445 t y (G.n - k)) =
      y k + expIdentity_2 b (G.submoduleInProof_18 k) (G.π k * G.submoduleInProof_445 t y (G.n - (k + 1))) := by
  rw [G.submoduleIdentity_123 t y hk, zModIdentity_2, expIdentityIdentity, zModIdentity_2]

private abbrev ExpIdentityCarrier_3 : Type :=
  ((k : Fin G.n) → expIdentity D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) × expIdentity D G.B₀ ×
    expIdentity D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
      (Fin G.N → expIdentity D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × expIdentity D G.B₀)

private def unpairPair_2 (ω : MixedSampleSpace) : G.ExpIdentityCarrier_3 :=
  ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.unpairPair j ω, G.ZcImpl j ω))

private def expIdentitySubmodule_3 (x : (k : Fin G.n) → expIdentity D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    ∀ k : ℕ, expIdentity D (G.submoduleInProof_18 k) :=
  fun k => if h : k < G.n then x ⟨k, h⟩ else 0

private def submoduleInProof_404 (t : G.ExpIdentityCarrier_3) : G.ExpIdentityCarrier_3 :=
  ((fun k : Fin G.n => expIdentity_2 b (G.submoduleInProof_18 k) (G.submoduleInProof_445 0 (G.expIdentitySubmodule_3 t.1) (G.n - k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem injectiveSubmodule_2 : Function.Injective G.submoduleInProof_404 := by
  rintro ⟨x, z, r, w⟩ ⟨x', z', r', w'⟩ h
  simp only [submoduleInProof_404, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin G.n,
      G.submoduleInProof_445 0 (G.expIdentitySubmodule_3 x) (G.n - k) = G.submoduleInProof_445 0 (G.expIdentitySubmodule_3 x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp only [G.submoduleIdentity_123 0 _ k.2, zModIdentity_2] at e ⊢
    rw [e]
  have keyImpl : ∀ k : Fin G.n,
      G.submoduleInProof_445 0 (G.expIdentitySubmodule_3 x) (G.n - (k + 1)) = G.submoduleInProof_445 0 (G.expIdentitySubmodule_3 x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : G.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [G.submoduleIdentity_192 0 (G.expIdentitySubmodule_3 x) k.2, G.submoduleIdentity_192 0 (G.expIdentitySubmodule_3 x') k.2, keyImpl k] at e
  have e' := add_right_cancel e
  simpa [expIdentitySubmodule_3, k.2] using e'

private theorem smallEqSubmodule (T : MixedSampleSpace → 𝓞 L) {i : ℕ} (hi : i < G.n) (ω : MixedSampleSpace) :
    G.small T i ω = lieLeNorm b (expIdentity_2 b (G.submoduleInProof_18 i) (lieLeNorm b (G.X i ω) + G.π i * G.small T (i + 1) ω)) := by
  simp only [small, G.submoduleIdentity_144]
  exact G.submoduleIdentity_123 (T ω) (fun k => G.X k ω) hi

private theorem smallIdentity_4 (T : MixedSampleSpace → 𝓞 L) (ω : MixedSampleSpace) : G.small T G.n ω = T ω := by
  show G.submoduleInProof_124 T (G.n - G.n) ω = T ω
  rw [Nat.sub_self]
  rfl

private theorem smallIdentity_3 (ω : MixedSampleSpace) : ∀ d k, G.n - k = d → k ≤ G.n →
    (∀ i, k ≤ i → i < G.n →
      G.small (fun _ => 0) i ω = lieLeNorm b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∧
      G.small (fun ω => lieLeNorm b (G.R ω)) i ω =
        lieLeNorm b (G.X i ω) + G.π i * G.small (fun ω => lieLeNorm b (G.R ω)) (i + 1) ω) →
    G.small (fun _ => 0) k ω + G.icoInProof k * lieLeNorm b (G.R ω) = G.small (fun ω => lieLeNorm b (G.R ω)) k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have hknImpl : k = G.n := by omega
    subst hknImpl
    rw [G.smallIdentity_4, G.smallIdentity_4]
    simp [icoInProof]
  | succ d ih =>
    intro k hd hk hno
    have hknImpl : k < G.n := by omega
    have h1 := ih (k + 1) (by omega) (by omega) (fun i hi1 hi2Impl => hno i (by omega) hi2Impl)
    obtain ⟨hw0, hLogLeR⟩ := hno k le_rfl hknImpl
    have hPi : G.icoInProof k = G.π k * G.icoInProof (k + 1) := Finset.prod_eq_prod_Ico_succ_bot hknImpl _
    rw [hw0, hLogLeR, ← h1, hPi]
    ring

private theorem unfoldMeasureRealMonoLe_6 {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem sumBound_110 (s : Finset ℕ) (A : ℕ → MixedSampleSpace → Prop) :
    eventProbability (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, eventProbability (A i) := by
  unfold eventProbability
  have e : {ω | ∃ i ∈ s, A i ω} = ⋃ i ∈ s, {ω | A i ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

private theorem addBound_360 (A B : MixedSampleSpace → Prop) : eventProbability (fun ω => A ω ∨ B ω) ≤ eventProbability A + eventProbability B := by
  unfold eventProbability
  have e : {ω | A ω ∨ B ω} = {ω | A ω} ∪ {ω | B ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_union_le _ _

private theorem smallBound_4 (T : MixedSampleSpace → 𝓞 L) (hT : ∀ ω ω', G.R ω = G.R ω' → T ω = T ω')
    (hEqInProof_35 : ∀ ω, univSup_2 b (T ω) < G.MatrixTraceCondition) {i : ℕ} (hi : i < G.n) :
    eventProbability (fun ω => G.small T i ω ≠ lieLeNorm b (G.X i ω) + G.π i * G.small T (i + 1) ω) ≤ 1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin G.n)
      (fun k : Fin G.n => expIdentity D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀))).prodCongr
      (Equiv.refl (expIdentity D G.B₀ × expIdentity D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → expIdentity D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × expIdentity D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have hUe : IsUniformLocal fun ω => e (G.unpairPair_2 ω) := ExportDependsOnTheory.submoduleIndep G.valuationIdentity_2 e
  obtain ⟨singleInProof_50, -, hind⟩ :=
    (indepIff (E := fun ω => (e (G.unpairPair_2 ω)).1) (E' := fun ω => (e (G.unpairPair_2 ω)).2)).mp hUe
  have hF : IsDeterminedBy (fun ω => G.π i * G.small T (i + 1) ω) (fun ω => (e (G.unpairPair_2 ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : G.R ω = G.R ω' := h2
    show G.π i * G.small T (i + 1) ω = G.π i * G.small T (i + 1) ω'
    congr 1
    simp only [small, G.submoduleIdentity_144]
    rw [hT ω ω' hR]
    apply G.submoduleIdentity_112 _ (by omega)
    intro m hm1 hm2Impl
    exact congrFun h1 ⟨⟨m, hm2Impl⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have hSmall : IsUniformLocal (G.X i) := singleInProof_50
  have overIndep_2 : Indep (G.X i) (fun ω => G.π i * G.small T (i + 1) ω) := hind.mono (fun _ _ h => h) hF
  have logHeightLeFinrank : (fun ω => G.small T i ω ≠ lieLeNorm b (G.X i ω) + G.π i * G.small T (i + 1) ω) =
      fun ω => lieLeNorm b (expIdentity_3 b (G.X i ω) (G.π i * G.small T (i + 1) ω)) ≠
        lieLeNorm b (G.X i ω) + G.π i * G.small T (i + 1) ω := by
    funext ω
    rw [G.smallEqSubmodule T hi ω, expIdentityIdentity, zModIdentity_2]
    try rfl
  rw [logHeightLeFinrank]
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.submoduleInProof_18 i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 : 1 ≤ c := G.law.one_le
  have hComputableGt : (Fintype.card D : ℝ) ≤ c := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
  have hOneLeReal_2 : 0 ≤ G.realInProof_12 := by linarith [G.hOneLeReal]
  obtain ⟨K, hK0, hK, hKu⟩ : ∃ K : ℝ, 0 ≤ K ∧ (∀ ω, (univSup_2 b (G.small T (i + 1) ω) : ℝ) ≤ K) ∧
      c ^ 4 * G.realInProof_12 * K * (G.u : ℝ) ≤ (G.submoduleInProof_18 i : ℝ) := by
    rcases Nat.lt_or_ge (i + 1) G.n with hlt | hgeImpl
    · refine ⟨(G.submoduleInProof_18 (i + 1) : ℝ), by positivity, fun ω => ?_, ?_⟩
      · rw [G.smallEqSubmodule T hlt ω]
        exact_mod_cast (univSupLtQ b _).le
      · have integerInProof_15 : (G.u : ℝ) * (G.u : ℝ) * (G.submoduleInProof_18 (i + 1) : ℝ) = (G.submoduleInProof_18 i : ℝ) := by
          obtain ⟨t, ht⟩ : ∃ t, G.n - i - 1 = t + 1 := ⟨G.n - i - 2, by omega⟩
          have ht' : G.n - (i + 1) - 1 = t := by omega
          simp only [submoduleInProof_18, u]
          rw [ht, ht']
          push_cast
          ring
        have hle : c ^ 4 * G.realInProof_12 ≤ (G.u : ℝ) := G.le_u
        calc c ^ 4 * G.realInProof_12 * (G.submoduleInProof_18 (i + 1) : ℝ) * (G.u : ℝ)
            = (c ^ 4 * G.realInProof_12) * ((G.u : ℝ) * (G.submoduleInProof_18 (i + 1) : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.u : ℝ) * (G.submoduleInProof_18 (i + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
          _ = (G.submoduleInProof_18 i : ℝ) := by rw [← integerInProof_15]; ring
    · have hinImpl : i + 1 = G.n := by omega
      refine ⟨(G.MatrixTraceCondition : ℝ), by positivity, fun ω => ?_, ?_⟩
      · rw [hinImpl, G.smallIdentity_4]
        exact_mod_cast (hEqInProof_35 ω).le
      · have integerInProof_15 : (G.submoduleInProof_18 i : ℝ) = (G.u : ℝ) * (G.B₀ : ℝ) := by
          have h0 : G.n - i - 1 = 0     := by omega
          simp only [submoduleInProof_18, u]
          rw [h0]
          push_cast
          ring
        have hle : c ^ 4 * G.realInProof_12 * (G.MatrixTraceCondition : ℝ) ≤ (G.B₀ : ℝ) := G.hRealBound_3
        rw [integerInProof_15]
        calc c ^ 4 * G.realInProof_12 * (G.MatrixTraceCondition : ℝ) * (G.u : ℝ) = (G.u : ℝ) * (c ^ 4 * G.realInProof_12 * (G.MatrixTraceCondition : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * (G.B₀ : ℝ)    := mul_le_mul_of_nonneg_left hle hu.le
  have hB : ∀ ω, univSup_2 b (G.π i * G.small T (i + 1) ω) ≤ ⌊c ^ 3 * G.realInProof_12 * K⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (univSup_2 b (G.π i * G.small T (i + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.π i : 𝓞 L) : L) * univSup_2 b (G.small T (i + 1) ω) :=
          G.law.univSupLeNumberField _ _
      _ ≤ c ^ 3 * G.realInProof_12 * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left (G.normLeHeight i) hc3) (hK ω) (Nat.cast_nonneg _)
            (mul_nonneg hc3 hOneLeReal_2)
  refine (addLeCard_2 b hSmall overIndep_2 hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl : (⌊c ^ 3 * G.realInProof_12 * K⌋₊ : ℝ) ≤ c ^ 3 * G.realInProof_12 * K := Nat.floor_le (mul_nonneg (mul_nonneg hc3 hOneLeReal_2) hK0)
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.realInProof_12 * K⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.realInProof_12 * K) * (G.u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hComputableGt hfl (Nat.cast_nonneg _) (by linarith)) hu.le
    _ = c ^ 4 * G.realInProof_12 * K * (G.u : ℝ) := by ring
    _ ≤ (G.submoduleInProof_18 i : ℝ) := hKu
    _ = 1 * (G.submoduleInProof_18 i : ℝ) := by ring

theorem locIdentity_10 : ∃ γ : mixedRenamingGroup,
    (∀ k < G.n, moveVar γ (G.X k) = fun ω => expIdentity_2 b (G.submoduleInProof_18 k) (G.small (fun _ => 0) k ω)) ∧ moveVar γ G.R = G.R ∧
      moveVar γ G.Z = G.Z ∧ (∀ j < G.N, moveVar γ (G.unpairPair j) = G.unpairPair j ∧ moveVar γ (G.ZcImpl j) = G.ZcImpl j) ∧
      ∀ k < G.n, eventProbability (fun ω => lieLeNorm b (moveVar γ (fun ω => expIdentity_3 b (G.X k ω) (G.icoInProof k * lieLeNorm b (G.R ω))) ω) ≠
        G.small (fun ω => lieLeNorm b (G.R ω)) k ω) ≤ 2 * G.n / (G.u : ℝ) := by
  classical
  let e : G.ExpIdentityCarrier_3 ≃ G.ExpIdentityCarrier_3 := Equiv.ofBijective G.submoduleInProof_404 G.injectiveSubmodule_2.bijective_of_finite
  have hU : IsUniformLocal fun ω => e (G.unpairPair_2 ω) := ExportDependsOnTheory.submoduleIndep G.valuationIdentity_2 e
  obtain ⟨γ, hγ⟩ := conj' G.valuationIdentity_2.1 hU.1 (ExportDependsOnTheory.bothInProof G.valuationIdentity_2 hU)
  have hc : ∀ ω, G.unpairPair_2 (γ.1.symm ω) = G.submoduleInProof_404 (G.unpairPair_2 ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < G.n, moveVar γ (G.X k) = fun ω => expIdentity_2 b (G.submoduleInProof_18 k) (G.small (fun _ => 0) k ω) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : G.ExpIdentityCarrier_3 => t.1 ⟨k, hk⟩) (hc ω)
    change G.X k (γ.1.symm ω) = expIdentity_2 b (G.submoduleInProof_18 k) (G.small (fun _ => 0) k ω)
    refine h1.trans ?_
    change expIdentity_2 b (G.submoduleInProof_18 k) (G.submoduleInProof_445 0 (G.expIdentitySubmodule_3 (fun k : Fin G.n => G.X k ω)) (G.n - k)) = _
    congr 1
    simp only [small, G.submoduleIdentity_144]
    exact G.submoduleIdentity_112 0 (by omega) (fun m _ hm2Impl => by simp [expIdentitySubmodule_3, hm2Impl])
  have hR : moveVar γ G.R = G.R := funext fun ω => congrArg (fun t : G.ExpIdentityCarrier_3 => t.2.2.1) (hc ω)
  have hZImpl : moveVar γ G.Z = G.Z := funext fun ω => congrArg (fun t : G.ExpIdentityCarrier_3 => t.2.1) (hc ω)
  have hcop : ∀ j < G.N, moveVar γ (G.unpairPair j) = G.unpairPair j ∧ moveVar γ (G.ZcImpl j) = G.ZcImpl j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : G.ExpIdentityCarrier_3 => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : G.ExpIdentityCarrier_3 => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  refine ⟨γ, hX, hR, hZImpl, hcop, ?_⟩
  intro k hk
  have hgood : ∀ ω, (∀ i, k ≤ i → i < G.n →
      G.small (fun _ => 0) i ω = lieLeNorm b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∧
      G.small (fun ω => lieLeNorm b (G.R ω)) i ω =
        lieLeNorm b (G.X i ω) + G.π i * G.small (fun ω => lieLeNorm b (G.R ω)) (i + 1) ω) →
      lieLeNorm b (moveVar γ (fun ω => expIdentity_3 b (G.X k ω) (G.icoInProof k * lieLeNorm b (G.R ω))) ω) =
        G.small (fun ω => lieLeNorm b (G.R ω)) k ω := by
    intro ω hno
    have h1 := G.smallIdentity_3 ω (G.n - k) k rfl hk.le hno
    have hBoundedDegreeIdentity : G.X k (γ.1.symm ω) = expIdentity_2 b (G.submoduleInProof_18 k) (G.small (fun _ => 0) k ω) := congrFun (hX k hk) ω
    have hMulLeMax : G.R (γ.1.symm ω) = G.R ω := congrFun hR ω
    change lieLeNorm b (expIdentity_3 b (G.X k (γ.1.symm ω)) (G.icoInProof k * lieLeNorm b (G.R (γ.1.symm ω)))) = _
    rw [hBoundedDegreeIdentity, hMulLeMax, expIdentity_3, ← expIdentityIdentity, h1, G.smallEqSubmodule _ hk ω, zModIdentity_2]
  have hw0 : ∀ i < G.n, eventProbability (fun ω => G.small (fun _ => 0) i ω ≠
      lieLeNorm b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω) ≤ 1 / (G.u : ℝ) := fun i hi =>
    G.smallBound_4 (fun _ => 0) (fun _ _ _ => rfl)
      (fun ω => by
        show univSup_2 b 0 < G.MatrixTraceCondition
        rw [show univSup_2 b (0 : 𝓞 L) = 0 by simp [univSup_2]]
        exact Nat.pos_of_ne_zero (NeZero.ne _)) hi
  have hLogLeR : ∀ i < G.n, eventProbability (fun ω => G.small (fun ω => lieLeNorm b (G.R ω)) i ω ≠
      lieLeNorm b (G.X i ω) + G.π i * G.small (fun ω => lieLeNorm b (G.R ω)) (i + 1) ω) ≤ 1 / (G.u : ℝ) :=
    fun i hi => G.smallBound_4 (fun ω => lieLeNorm b (G.R ω))
      (fun ω ω' h => by show lieLeNorm b (G.R ω) = lieLeNorm b (G.R ω'); rw [h])
      (fun ω => univSupLtQ b (G.R ω)) hi
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  calc eventProbability (fun ω => lieLeNorm b (moveVar γ (fun ω => expIdentity_3 b (G.X k ω) (G.icoInProof k * lieLeNorm b (G.R ω))) ω) ≠
        G.small (fun ω => lieLeNorm b (G.R ω)) k ω)
      ≤ eventProbability (fun ω => ∃ i ∈ Finset.Ico k G.n,
          (G.small (fun _ => 0) i ω ≠ lieLeNorm b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∨
          G.small (fun ω => lieLeNorm b (G.R ω)) i ω ≠
            lieLeNorm b (G.X i ω) + G.π i * G.small (fun ω => lieLeNorm b (G.R ω)) (i + 1) ω)) := by
        apply unfoldMeasureRealMonoLe_6
        intro ω hω
        by_contra hno
        push Not at hno
        exact hω (hgood ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k G.n, eventProbability (fun ω =>
          G.small (fun _ => 0) i ω ≠ lieLeNorm b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∨
          G.small (fun ω => lieLeNorm b (G.R ω)) i ω ≠
            lieLeNorm b (G.X i ω) + G.π i * G.small (fun ω => lieLeNorm b (G.R ω)) (i + 1) ω) :=
        sumBound_110 _ _
    _ ≤ ∑ i ∈ Finset.Ico k G.n, 2 / (G.u : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := (Finset.mem_Ico.mp hi).2
        have h2 : 2 / (G.u : ℝ) = 1 / (G.u : ℝ) + 1 / (G.u : ℝ) := by ring
        rw [h2]
        exact (addBound_360 _ _).trans (add_le_add (hw0 i hi') (hLogLeR i hi'))
    _ ≤ 2 * G.n / (G.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_div_assoc']
        apply div_le_div_of_nonneg_right _ hu.le
        have : ((G.n - k : ℕ) : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith

end BasisPrimesNeZeroData
end ZeroFreeHalfPlane.Field
