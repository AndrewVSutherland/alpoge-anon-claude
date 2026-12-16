module
public import P.ResidueGeometry.UnipotentAveraging.AckMembership
public import P.ResidueGeometry.UnipotentAveraging.LamBound

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)

theorem arithmeticInitCondition {s : Sc} {𝒮 : FamImpl A n C₀ s} {j : ℕ} {B : boxInitCondition s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : InitCondition d 𝒮 B G ε D) (hε : ε ≤ ε') : InitCondition d 𝒮 B G ε' D :=
  ⟨h.rat, h.lift.mono hε hε, h.off⟩

theorem ratMono {s : Sc} (hs : toAffinePoint_2 s) {𝒮 : FamImpl A n C₀ s} {j : ℕ} {B : boxInitCondition s n C₀ j}
    {y : A.M.F} {R R' D D' ε ε' : ℝ} (h : MvPolynomialSmallAevalIsLeftData d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D')
    (hε : ε ≤ ε') :
    MvPolynomialSmallAevalIsLeftData d 𝒮 B y R' D' ε' := by
  have hl : ε * s.lam ≤ ε' * s.lam := mul_le_mul_of_nonneg_right hε hs.lamStrictBound.le
  exact ⟨h.rat.mono hR hD, h.hDistBound_3, h.shadow.mono hε fun _ ⟨yo, sh, range, isOpenMemTarget⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, isOpenMemTarget.trans hl⟩⟩

theorem resLam_3 {s : Sc} {p : Nat.Primes} (S : LamDenseIsDenseLamData (p := p) (A.res p) n s.lam s.subringMembership) {q q' : ℕ}
    [NeZero q] [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n)
    {y G : (A.res p).M.F}
    {yo : (MixedSampleSpace → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (isOpenMemTarget : dist y (S.evalEqZero_2 (yo B.X)) ≤ δ)
    (lift : ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist G (S.evalEqZero_2 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ hiN s.subringMembership s.lam • G)) (y ⊞₂ hiN s.subringMembership s.lam • G) ≤ e) :
    PderivGtCondition S.T s j (e + 2 * δ + 2 * (hiN s.subringMembership s.lam * ε)) q' yo := by
  intro X Y E hXY hE
  have hComapEqHB := B.valuationIdentity_2 hq hq'
  obtain ⟨k, hk⟩ := conj' hComapEqHB.1 hXY.1 fun c => (hComapEqHB.2 c).trans (hXY.2 c).symm
  obtain rfl : moveVar k B.X = X := funext fun ω => congrArg Prod.fst (congrFun hk ω)
  obtain rfl : moveVar k B.Y = Y := funext fun ω => congrArg Prod.snd (congrFun hk ω)
  obtain ⟨E₁, rfl⟩ : ∃ E₁, moveVar k E₁ = E := ⟨_, zIdentity_4 k E⟩
  obtain ⟨E₂, rfl⟩ : ∃ E₂, moveVar (B.g p) E₂ = E₁ := ⟨_, zIdentity_4 _ E₁⟩
  have uXY := indepIff.1 hComapEqHB
  have hByIdentity_36 : FilterPrimesPrimesCondition s (moveVar (B.g p) E₂) (lieLeNorm B.Y) := by
    have h := hE.locInProof (locInProof_13 (uXY.2.1.locInProof k).1) k⁻¹
    rwa [show moveVar k⁻¹ (lieLeNorm (moveVar k B.Y)) = lieLeNorm (moveVar k⁻¹ (moveVar k B.Y)) from rfl, eIdentity,
      eIdentity] at h
  have hLamSubmoduleIdentity : FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y) := by
    have h := hByIdentity_36.locInProof (locInProof_13 uXY.2.1.1) (B.g p)⁻¹
    have hY : moveVar (B.g p)⁻¹ B.Y = B.Y :=
      (congrArg (moveVar (B.g p)⁻¹) (B.mvPolynomialInl_2 p)).symm.trans (eIdentity _ _)
    rwa [show moveVar (B.g p)⁻¹ (lieLeNorm B.Y) = lieLeNorm (moveVar (B.g p)⁻¹ B.Y) from rfl, hY, eIdentity] at h
  have hEqvIdentity_6 := (S.T.eqvReflSubmoduleMatrix j hj).eqv
  set c := hiN s.subringMembership s.lam
  set g := B.g p
  set a := S.evalEqZero_2 (yo B.X)
  set b := S.evalEqZero_2 (S.T.G j E₂)
  have hb : S.evalEqZero_2 (S.T.G j (moveVar g E₂)) = g • b := by rw [← hEqvIdentity_6 g E₂ hLamSubmoduleIdentity.1, S.appMapTopEq]
  have hshift : mvPolynomialPolynomial_2 (moveVar k B.X) (fun ω => (p : ℤ) * lieLeNorm (moveVar k B.Y) ω) = moveVar k (moveVar g B.X) := by
    rw [B.mvPolynomialInl]; rfl
  calc _ = dist (g • (a ⊞₂ c • b)) (a ⊞₂ c • (g • b)) := by
        rw [hshift, ← eqv k _ (uXY.1.locInProof g), ← eqv g _ uXY.1, ← eqv k _ uXY.1, ← hEqvIdentity_6 k _ hByIdentity_36.1,
          ← smul_comm k c, ← isometrySmulLipschitzWithEq, ← isometrySmulLipschitzWithEq, _root_.dist_smul, ← S.distIdentity_8, S.coneIdentityMatrixEq, S.coneIdentityMatrixEq,
          S.isometryDistEqEq, S.appMapTopEq, hb, ← smul_comm g c, ← isometrySmulLipschitzWithEq]
    _ ≤ _ := by
      set z := y ⊞₂ c • G
      have side : ∀ w, dist G w ≤ ε → dist z (a ⊞₂ c • w) ≤ δ + c * ε := fun w hw => by
        refine (distBound y (c • G) a (c • w)).trans ?_
        rw [RadialMetricAction.distIdentity]
        exact add_le_add isOpenMemTarget (mul_le_mul_of_nonneg_left hw c.2)
      have one := side b (lift E₂ hLamSubmoduleIdentity)
      have two := side (g • b) (hb ▸ lift _ hByIdentity_36)
      rw [dist_comm, ← _root_.dist_smul g] at one
      linarith [dist_triangle4 (g • (a ⊞₂ c • b)) (g • z) z (a ⊞₂ c • (g • b))]

include h₀
theorem mapsToIdentity : ∀ᶠ s : Sc in subIff_2, ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n →
    ∀ (B : boxInitCondition s n C₀ j) (G y : A.M.F) (R D D' ε ε' ς e : ℝ), InitCondition d 𝒮 B G ε' D' →
    MvPolynomialSmallAevalIsLeftData d 𝒮 B y R D ε → MatrixAlgCondition B y G ς e →
    EvalGtNcardCondition (ε + ε' + ς) fun p => ∃ yo, submoduleInProof_7 (𝒮 p).T j (ε * s.lam) yo ∧
      PderivGtCondition (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.logHeightLeFinrank_2 n C₀ (ex n j)) yo ∧
      dist (A.reduceFiltration p.1 y) ((𝒮 p).evalEqZero_2 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [subIff_6, arithmeticSubIff_4 n h₀] with s hs expIdentityBound 𝒮 j hj B G y R D D' ε ε' ς e famZMod_3 st mv
  refine (st.shadow.depGt famZMod_3.lift).depGt mv |>.mono le_rfl
    fun p ⟨⟨⟨yo, sh, _, isOpenMemTarget⟩, lift⟩, move⟩ => ?_
  obtain ⟨E₀, distInProof_12⟩ := expIdentityBound (ex n j) B.naturalInProof_2 (oneBound_19 n j) p
  have := (lift E₀ distInProof_12).trans' dist_nonneg
  refine ⟨yo, sh, (resLam_3 (𝒮 p) (s.leAddLeftLamIdentityLe _ _ _) (s.leAddLeftLamIdentityLe _ _ _) B hj.le sh.eqv isOpenMemTarget lift
    move).mono (by nlinarith [hs.arithmeticLeLam]), isOpenMemTarget⟩

include hA
theorem iterate (b : ℕ) (hb : 0 < b) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in subIff_2,
    ∀ (𝒮 : FamImpl A n C₀ s) (j : ℕ), j < n → ∀ (B : boxInitCondition s n C₀ j) (G : A.M.F),
    InitCondition d 𝒮 B G (s.erImpl a) (s.lam ^ c) → ∃ y, MvPolynomialSmallAevalIsLeftData d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.erImpl b) ∧
      MatrixAlgCondition B y G (s.erImpl b) (3 * (s.erImpl b * s.lam) + 1) := by
  obtain ⟨a₁, hstepImpl⟩ := lamBound_26 hA h₀ (3 * b + 4)
  obtain ⟨a₂, honeImpl⟩ := ackMembership hA h₀ (3 * b + 4)
  refine ⟨max a₁ a₂, fun c => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hstepImpl c
  obtain ⟨C₂, hC₂⟩ := honeImpl c
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [hC₁, hC₂, subIff_6, aevalIdentity_9 12 (2 * b + 3), lamBound 1 (C₁ + C₂ + 2)]
    with s hst hon hs hl hJImpl 𝒮 j hj B G hG
  have hAlgebraMapNeZero := hs.lamStrictBound
  have ht := hs.valuePos_5
  have e₁ := hs.valuePos_4 (3 * b + 4)
  have e₂ := hs.valuePos_4 (2 * b)
  obtain ⟨P, hP, hPl, hEvalGtElim, hPe⟩ : ∃ P : ℝ, 1 ≤ P ∧ 12 * P * s.t ≤ s.lam ∧
      s.t ^ 2 = P * s.erImpl (2 * b) ∧ 4 * P * s.erImpl (3 * b + 4) ≤ s.erImpl b := by
    have h := hs.powIdentity_20 (2 * b + 2) (b + 2)
    rw [show b + 2 + (2 * b + 2) = 3 * b + 4 by ring] at h
    have h' : s.t ^ (2 * b) * s.erImpl (2 * b) = 1 := by simpa [Sc.erImpl] using hs.powIdentity_20 (2 * b) 0
    have h₃ : s.t ^ (2 * b + 3) = s.t ^ (2 * b + 2) * s.t := by ring
    refine ⟨s.t ^ (2 * b + 2), one_le_pow₀ (by linarith [hs.t]), by linarith,
      by linear_combination (-s.t ^ 2) * h', by
        nlinarith [hs.mulBoundInProof_8 (show b < b + 2 by omega), hs.valuePos_4 (b + 2)]⟩
  obtain ⟨M, polynomialInProof_121, hFlipConditionBound⟩ : ∃ M : ℕ, 2 * P < M ∧ (M : ℝ) ≤ 3 * P := ⟨⌊2 * P⌋₊ + 1, by
    push_cast; exact Nat.lt_floor_add_one _, by
      have := Nat.floor_le (by positivity : 0 ≤ 2 * P); push_cast; linarith⟩
  have normLeEval : ∀ i ≤ M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₂ + i * s.lam ^ C₁ ≤ s.lam ^ (C₁ + C₂ + 2) ∧
      ((i : ℝ) + 1) * s.erImpl (3 * b + 4) ≤ s.erImpl b := by
    intro i hi
    have hi : (i : ℝ) ≤ 3 * P := (Nat.cast_le.2 hi).trans hFlipConditionBound
    have hilImpl : (i : ℝ) ≤ s.lam := by nlinarith [hs.t]
    have hD : (i : ℝ) * s.lam ^ C₁ ≤ s.lam ^ (C₁ + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right hilImpl (by positivity)
    have := hs.lamBound_8 (a := C₂) (b := C₁ + 1) (m := C₁ + C₂ + 2) (by omega) (by omega)
    refine ⟨?_, by linarith, by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_right hi (by positivity : (0 : ℝ) ≤ 4 * s.lam * s.t),
      mul_le_mul_of_nonneg_right (show 2 ≤ s.lam by linarith [hs.factorialBound]) (sq_nonneg s.lam)]
  obtain ⟨i, hi, y, hy, good⟩ := existsValuationCondition (M := M) (N₀ := (s.t * s.lam) ^ 2)
    (St := fun i y => MvPolynomialSmallAevalIsLeftData d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t))
      (s.lam ^ C₂ + i * s.lam ^ C₁) ((i + 1) * s.erImpl (3 * b + 4))) (N := fun y : A.M.F => radius y ^ 2)
    (ValuationCondition := fun y => MatrixAlgCondition B y G (s.erImpl b) (3 * (s.erImpl b * s.lam) + 1))
    (κ := s.erImpl (2 * b) * s.lam ^ 2 / 2)
    (by positivity) (fun y => sq_nonneg _) (by nlinarith [mul_pos e₂ (pow_pos hAlgebraMapNeZero 2)])
    (by
      obtain ⟨y, hy, hn⟩ := hon 𝒮 j hj B G (arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (le_max_right a₁ a₂)))
      exact ⟨y, ratMono hs hy (by simp) (by simp) (by simp),
        pow_le_pow_left₀ (valueNonneg _) hn 2⟩)
    (by
      intro i hi y hy hN
      obtain ⟨hR, hD, hE⟩ := normLeEval i hi.le
      obtain ⟨y', Ψ, -, hy', hn', algebraMapInProof_147⟩ := hst 𝒮 j hj B G y _ _ _
        (arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (le_max_left _ _))) hy hR (by linarith)
        (by linarith [hs.mulLeOne_2 hb]) (by nlinarith [valueNonneg y, mul_pos ht hAlgebraMapNeZero])
      by_cases small : Ψ ≤ (s.erImpl b * s.lam) ^ 2
      · refine .inl (algebraMapInProof_147.mono (hs.powLePowOfLeOneInvPosLe (by omega)) fun p hp => hp.trans ?_)
        linarith [(Real.sqrt_le_sqrt small).trans_eq (Real.sqrt_sq (mul_pos (hs.valuePos_4 b) hAlgebraMapNeZero).le)]
      refine .inr ⟨y', ratMono hs hy' (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith), ?_⟩
      have := mul_le_mul_of_nonneg_right (hs.mulBoundInProof_8 (show 2 * b < 3 * b + 4 by omega))
        (sq_nonneg s.lam)
      have evalIdentity : (s.erImpl b * s.lam) ^ 2 = s.erImpl (2 * b) * s.lam ^ 2 := by unfold Sc.erImpl; ring
      nlinarith)
  obtain ⟨hR, hD, hE⟩ := normLeEval i hi.le
  exact ⟨y, ratMono hs hy hR hD hE, good⟩

theorem starIdentity {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCondition_3 d n C₀ j a c → KeepKeepData d n C₀ j a' C' := by
  obtain ⟨a₀, hitImpl⟩ := iterate hA h₀ (a' + 1) (Nat.succ_pos a')
  refine ⟨max a₀ (a' + 1), fun c => ?_⟩
  refine (hitImpl c).imp fun C' hC' hS => ?_
  filter_upwards [famZMod_3 h₀ hS, hC', mapsToIdentity (d := d) h₀, subIff_6, aevalIdentity_9 10 a']
    with s lamInProof_116 hitImpl hper hs hl 𝒮
  obtain ⟨B, G, hG⟩ := lamInProof_116 𝒮
  obtain ⟨y, hy, algebraMapInProof_147⟩ := hitImpl 𝒮 j hj B G (arithmeticInitCondition hG (hs.powLePowOfLeOneInvPosLe (le_max_left _ _)))
  have hAlgebraMapNeZero := hs.lamStrictBound
  have hmarkedImpl : 100 * (s.erImpl (a' + 1) * s.lam) ≤ s.erImpl a' * s.lam := by
    have := mul_le_mul_of_nonneg_right (hs.addBound_26 a') hAlgebraMapNeZero.le
    linarith
  have h10Impl : 10 ≤ s.erImpl a' * s.lam := by
    have h1 : s.erImpl a' * s.t ^ a' = 1 := by simpa [mul_comm, Sc.erImpl] using hs.powIdentity_20 a' 0
    nlinarith [hs.valuePos_4 a']
  have hxl : s.erImpl (a' + 1) * s.lam ≤ s.erImpl a' * s.lam := by nlinarith [hs.valuePos_4 (a' + 1)]
  refine ⟨B.naturalInProof_3, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ hG hy algebraMapInProof_147).mono ?_
    fun p ⟨yo, sh, mapsToIdentity, isOpenMemTarget⟩ => ⟨yo, sh.mono hxl, mapsToIdentity.mono ?_, isOpenMemTarget.trans hxl⟩⟩
  · linarith [hs.addBound_26 a', hs.powLePowOfLeOneInvPosLe (le_max_right a₀ (a' + 1)), hs.valuePos_4 (a' + 1)]
  · nlinarith [mul_le_mul_of_nonneg_right (hs.powLePowOfLeOneInvPosLe (le_max_right a₀ (a' + 1))) hAlgebraMapNeZero.le]

end ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases
