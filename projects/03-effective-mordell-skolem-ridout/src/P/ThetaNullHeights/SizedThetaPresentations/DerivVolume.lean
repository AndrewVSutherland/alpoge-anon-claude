module
public import P.ThetaNullHeights.SizedThetaPresentations.ArithmeticAbelianHeightsCarrier
public import P.ThetaNullHeights.SizedThetaPresentations.MvPolynomialEqAlgebraMap

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Arithmetic.MatrixConditionSubmonoidSingleData Arithmetic.AbelianHeights Fintype Complex
open scoped Nat

variable {g M : ℕ}

private theorem powEqExp_8 {M : ℕ} (hM : 0 < M) : expInProof_7 M ^ (8 * M) = exp (2 * Real.pi * I / M) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [expInProof_7, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem expIdentity_213 {M : ℕ} (hM : 0 < M) (n : ℕ) :
    exp (2 * Real.pi * I / M) ^ n = exp (2 * Real.pi * I / M) ^ (n % M) := by
  refine pow_eq_pow_mod n ?_
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I / M) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

private theorem algebraMapIdentity_399 (T : ConeConeFrameData g M) :
    algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 T.root) =
      algebraMap ℂ (SubalgebraOpensCarrier g) (expInProof_7 M) := by
  rw [ConeConeFrameData.algebraMapIdentity_76, T.hRootEqAlgebraMap,
    show algebraMap ℂ (FractionRingSubalgebraOpensCarrier g) (expInProof_7 M) =
      algebraMap (subalgebraOpens g) (FractionRingSubalgebraOpensCarrier g) (algebraMap ℂ (subalgebraOpens g) (expInProof_7 M)) from rfl,
    algebraMapIdentity_116, AlgHom.commutes]

theorem ConeConeFrameData.algebraMapIdentity_444 (T : ConeConeFrameData g M) (hM : 0 < M) (n : ℕ) :
    algebraMap ℂ (SubalgebraOpensCarrier g) (exp (2 * Real.pi * I / M) ^ n) =
      algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.root ^ (8 * M * (n % M)))) := by
  rw [expIdentity_213 hM, ← powEqExp_8 hM, ← pow_mul]
  simp only [map_pow, algebraMapIdentity_399]

theorem ConeConeFrameData.algebraMapEqSubalgebraOpens_3 (T : ConeConeFrameData g M) (E : Fin g → CharZeroDerivationRankGermData g M) :
    algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.D E)) = T.c * subalgebraOpens_7 g (subalgebraOpens_4 M E) := by
  rw [ConeConeFrameData.algebraMapIdentity_76, T.hAlgebraMapIdentity, algebraMapEqSubalgebraOpens]

theorem volumeAlgebraMap (T : ConeConeFrameData g M) {N : ℕ} {k : Fin T.r}
    (P : DerivDerivationVolumeMinorData (T.ConeCarrier N k) (CharZeroDerivationRankGermData g M) g (algebraMapSubalgebraOpens (g := g) M))
    (hPc : P.carrierInProof_2 = subalgebraOpens_13 M) (hPv : P.volume = subalgebraOpens_14 g T.c) (E : Fin g → CharZeroDerivationRankGermData g M)
    (j : Fin g) (e : CharZeroDerivationRankGermData g M) :
    ∑ l, P.polynomialMvPolynomial_7 E j l * subalgebraOpens_13 M e l =
      algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.D (Function.update E j e))) := by
  have h := P.sumEqAlgebraMap_2 E j e
  rw [hPc] at h
  rw [h, P.hAlgebraMapEqVolume, hPv, hPc, matrixEqMul_48, ConeConeFrameData.algebraMapEqSubalgebraOpens_3]

theorem derivField (T : ConeConeFrameData g M) {N : ℕ} {k : Fin T.r}
    (P : DerivDerivationVolumeMinorData (T.ConeCarrier N k) (CharZeroDerivationRankGermData g M) g (algebraMapSubalgebraOpens (g := g) M))
    (hNatDegreeLeN : ∀ j f, P.deriv j f = derivationInProof_9 j f) (E : Fin g → CharZeroDerivationRankGermData g M) (j : Fin g)
    (a b : CharZeroDerivationRankGermData g M) :
    algebraMapSubalgebraOpens M b * P.field E j (algebraMapSubalgebraOpens M a) - algebraMapSubalgebraOpens M a * P.field E j (algebraMapSubalgebraOpens M b) =
      ∑ l, P.polynomialMvPolynomial_7 E j l * (algebraMapSubalgebraOpens M b * derivationInProof_9 l (algebraMapSubalgebraOpens M a) -
        algebraMapSubalgebraOpens M a * derivationInProof_9 l (algebraMapSubalgebraOpens M b)) := by
  simp [DerivDerivationVolumeMinorData.field, Finset.mul_sum, ← Finset.sum_sub_distrib, hNatDegreeLeN]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem derivVolume_2 (T : ConeConeFrameData g M) (hM : 0 < M) (h2 : 2 ∣ M) {N : ℕ} {k : Fin T.r}
    (P : DerivDerivationVolumeMinorData (T.ConeCarrier N k) (CharZeroDerivationRankGermData g M) g (algebraMapSubalgebraOpens (g := g) M))
    (hNatDegreeLeN : ∀ j f, P.deriv j f = derivationInProof_9 j f) (hPc : P.carrierInProof_2 = subalgebraOpens_13 M)
    (hPv : P.volume = subalgebraOpens_14 g T.c) (E : Fin g → CharZeroDerivationRankGermData g M) (j : Fin g) {a b c d : CharZeroDerivationRankGermData g M}
    (h : EvenCondition a b c d) :
    ∃ (q : ArithmeticAbelianHeightsCarrier_4 g → ArithmeticAbelianHeightsCarrier_5 g M) (n : ArithmeticAbelianHeightsCarrier_4 g → ℕ),
      (2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_7 g (expInProof_5 M c) * subalgebraOpens_7 g (expInProof_5 M d) *
          (algebraMapSubalgebraOpens M b * P.field E j (algebraMapSubalgebraOpens M a) -
            algebraMapSubalgebraOpens M a * P.field E j (algebraMapSubalgebraOpens M b)) =
        ∑ p, algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.root ^ (8 * M * (n p % M)) *
          X (Sum.inl (T.hConeEquiv.symm (q p).2.2.1)) * T.D (Function.update E j (q p).2.2.2))) *
            algebraMapSubalgebraOpens M (q p).1 * algebraMapSubalgebraOpens M (q p).2.1 := by
  obtain ⟨q, n, hw⟩ := expEqAlgebraMap hM h2 h
  refine ⟨q, n, ?_⟩
  rw [derivField T P hNatDegreeLeN, Finset.mul_sum]
  simp_rw [show ∀ l, (2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_7 g (expInProof_5 M c) * subalgebraOpens_7 g (expInProof_5 M d) *
      (P.polynomialMvPolynomial_7 E j l * (algebraMapSubalgebraOpens M b * derivationInProof_9 l (algebraMapSubalgebraOpens M a) -
        algebraMapSubalgebraOpens M a * derivationInProof_9 l (algebraMapSubalgebraOpens M b))) =
      P.polynomialMvPolynomial_7 E j l * ((2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_7 g (expInProof_5 M c) * subalgebraOpens_7 g (expInProof_5 M d) *
        (algebraMapSubalgebraOpens M b * derivationInProof_9 l (algebraMapSubalgebraOpens M a) -
          algebraMapSubalgebraOpens M a * derivationInProof_9 l (algebraMapSubalgebraOpens M b))) from fun l => by ring, hw,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs := volumeAlgebraMap T P hPc hPv E j (q p).2.2.2
  simp only [map_mul, ConeConeFrameData.algebraMapEqExp, ← ConeConeFrameData.algebraMapIdentity_444 T hM, ← hs,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

section Bounds

variable {σ : Type}

private theorem boundedDegree_15 {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (h : Bounded a P) : Bounded b P :=
  (boundedDegree_2 σ σ a b P P).1 hab h

private theorem boundedDegree_25 {a b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded a P) (hQ : Bounded b Q) :
    Bounded (a + b) (P * Q) :=
  (boundedDegree_2 σ σ a b P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegree_28 {a : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded a P) (e : ℕ) : Bounded (e * a) (P ^ e) :=
  (boundedDegree_2 σ σ a a P P).2.2.2.2.2.2.2.1 hP e

private theorem boundedDegreeMvPolynomial_59 (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 (X i) (X i)).2.2.1 i

private theorem boundedDegreeMvPolynomial_112 (m : ℕ) : Bounded m (C (m : ℤ) : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ m m 0 0).2.2.2.1 m (by simpa using (Nat.lt_two_pow_self).le)

private theorem boundedDegreeMembership_7 {ι : Type} [Fintype ι] {a : ℕ} (f : ι → MvPolynomial σ ℤ) (h : ∀ i, Bounded a (f i)) :
    Bounded (a + Fintype.card ι) (∑ i, f i) :=
  ((boundedDegree_2 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ f fun i _ => h i).1

private theorem boundedDegree_94 {a : ℕ} (p : Prop) [Decidable p] {P : MvPolynomial σ ℤ} (h : Bounded a P) :
    Bounded a (if p then P else 0) := by
  split_ifs
  · exact h
  · exact (boundedDegree_2 σ σ a a P P).2.1

end Bounds

theorem LevelCardFrameConeData.cardLeS_2 {T : ConeConeFrameData g M} {s : ℕ} (hs : LevelCardFrameConeData T s) :
    card (CharZeroDerivationRankGermData g M) ≤ s := by
  obtain ⟨τ, _, y, hy, hfam⟩ := hs.sized
  have h := hfam.2.1
  have hc : card (CharZeroDerivationRankGermData g M) = card T.cone.θ := (Fintype.card_congr T.hConeEquiv).symm
  simp only [Fintype.card_sum] at h
  omega

private theorem sumIdentity_470 {X L A B R : Type} [Fintype X] [Fintype L] [DecidableEq L] [CommRing A]
    [CommRing B] [CommRing R] (hMap_296 : A →+* B) (hMap_303 : B →+* R) (c : X → Prop) [DecidablePred c] (pr : X → L)
    (f : X → A) (w : L → R) :
    ∑ p, hMap_303 (hMap_296 (∑ x, if c x ∧ pr x = p then f x else 0)) * w p =
      ∑ x, if c x then hMap_303 (hMap_296 (f x)) * w (pr x) else 0 := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hc : c x
  · simp only [hc, true_and, apply_ite hMap_296, apply_ite hMap_303, map_zero, ite_mul, zero_mul, ↓reduceIte]
    rw [Finset.sum_ite_eq]
    simp
  · simp [hc]

open scoped Classical in
theorem derivVolume {G : ℕ → ℕ} (hG : ValuationCondition G) (hA : ArithmeticAbelianHeightsCondition_8 G) {s : ℕ} {T : ConeConeFrameData g M}
    (hL : ArithmeticAbelianHeightsCondition_13 g M) (hs : LevelCardFrameConeData T s) {N : ℕ} (k : Fin T.r)
    (P : DerivDerivationVolumeMinorData (T.ConeCarrier N k) (CharZeroDerivationRankGermData g M) g (algebraMapSubalgebraOpens (g := g) M))
    (hNatDegreeLeN : ∀ j f, P.deriv j f = derivationInProof_9 j f) (hPc : P.carrierInProof_2 = subalgebraOpens_13 M)
    (hPv : P.volume = subalgebraOpens_14 g T.c) (E : Fin g → CharZeroDerivationRankGermData g M) (j : Fin g) (a b : CharZeroDerivationRankGermData g M) :
    ∃ Q : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
      (∀ p, Bounded (G^[7] s) (Q p)) ∧
      ((2 ^ g * ((G^[2] s)!) ^ 2 : ℕ) : SubalgebraOpensCarrier g) *
          algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k)) ^ 2 *
          (algebraMapSubalgebraOpens M b * P.field E j (algebraMapSubalgebraOpens M a) -
            algebraMapSubalgebraOpens M a * P.field E j (algebraMapSubalgebraOpens M b)) =
        ∑ p, algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (Q p)) * algebraMapSubalgebraOpens M p.1 *
          algebraMapSubalgebraOpens M p.2 := by
  classical
  have hM : 0 < M := hL.2.1
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hL.2.2.1
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  obtain ⟨r₂, hr₂⟩ : ∃ r : CharZeroDerivationRankGermData g M, ∀ i, (r.1 i : ℕ) = ((a.1 i : ℕ) + b.1 i + a.1 i) % 2 ∧
      (r.2 i : ℕ) = ((a.2 i : ℕ) + b.2 i + a.2 i) % 2 :=
    ⟨(fun i => ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hM2⟩,
      fun i => ⟨_, Nat.lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) hM2⟩), fun i => ⟨rfl, rfl⟩⟩
  have hEven : ∀ c d, ArithmeticAbelianHeightsCondition_16 c a → ArithmeticAbelianHeightsCondition_16 d r₂ → EvenCondition a b c d := by
    intro c d hc hd i
    obtain ⟨h1, h1Impl⟩ := hc i
    obtain ⟨h3, h3Impl⟩ := hd i
    obtain ⟨h4, h4Impl⟩ := hr₂ i
    constructor <;> rw [Nat.even_iff] <;> omega
  have hkeyImpl : ∀ c d, ∃ (q : ArithmeticAbelianHeightsCarrier_4 g → ArithmeticAbelianHeightsCarrier_5 g M) (n : ArithmeticAbelianHeightsCarrier_4 g → ℕ),
      ArithmeticAbelianHeightsCondition_16 c a → ArithmeticAbelianHeightsCondition_16 d r₂ →
      (2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_7 g (expInProof_5 M c) * subalgebraOpens_7 g (expInProof_5 M d) *
          (algebraMapSubalgebraOpens M b * P.field E j (algebraMapSubalgebraOpens M a) -
            algebraMapSubalgebraOpens M a * P.field E j (algebraMapSubalgebraOpens M b)) =
        ∑ p, algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.root ^ (8 * M * (n p % M)) *
          X (Sum.inl (T.hConeEquiv.symm (q p).2.2.1)) * T.D (Function.update E j (q p).2.2.2))) *
            algebraMapSubalgebraOpens M (q p).1 * algebraMapSubalgebraOpens M (q p).2.1 := by
    intro c d
    by_cases hcd : ArithmeticAbelianHeightsCondition_16 c a ∧ ArithmeticAbelianHeightsCondition_16 d r₂
    · obtain ⟨q, n, h⟩ := derivVolume_2 T hM h2 P hNatDegreeLeN hPc hPv E j (hEven c d hcd.1 hcd.2)
      exact ⟨q, n, fun _ _ => h⟩
    · exact ⟨fun _ => (a, a, a, a), fun _ => 0, fun h1 h3 => absurd ⟨h1, h3⟩ hcd⟩
  choose q n hq using hkeyImpl
  obtain ⟨N₁, U₁, hN₁, hCone_27, hU₁, hch₁⟩ := mvPolynomialEqAlgebraMap_21 hG hA hs k a
  obtain ⟨N₂, U₂, hN₂, hPowEqOneLePow_49, hU₂, hch₂⟩ := mvPolynomialEqAlgebraMap_21 hG hA hs k r₂
  obtain ⟨K₁, hK₁⟩ : N₁ ∣ (G^[2] s)! := Nat.dvd_factorial hN₁ hCone_27
  obtain ⟨K₂, hK₂⟩ : N₂ ∣ (G^[2] s)! := Nat.dvd_factorial hN₂ hPowEqOneLePow_49
  set term : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × ArithmeticAbelianHeightsCarrier_4 g → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ :=
    fun x => C ((K₁ * K₂ : ℕ) : ℤ) * U₁ x.1 * U₂ x.2.1 * (T.root ^ (8 * M * (n x.1 x.2.1 x.2.2 % M)) *
      X (Sum.inl (T.hConeEquiv.symm (q x.1 x.2.1 x.2.2).2.2.1)) * T.D (Function.update E j (q x.1 x.2.1 x.2.2).2.2.2))
    with htermImpl
  refine ⟨fun p => ∑ x, if (ArithmeticAbelianHeightsCondition_16 x.1 a ∧ ArithmeticAbelianHeightsCondition_16 x.2.1 r₂) ∧
    ((q x.1 x.2.1 x.2.2).1, (q x.1 x.2.1 x.2.2).2.1) = p then term x else 0, fun p => ?_, ?_⟩
  · have hMs : M ≤ s := by have := hs.level; omega
    have hgs : g ≤ s := by have := hs.level; omega
    have hcc := hs.cardLeS_2
    have h5 : ∀ i, i ≤ 5 → G^[i] s ≤ G^[5] s := fun i hi => ValuationCondition.powLeSize hG hi le_rfl
    have hPowEqLeTrans_2 : 1000 ≤ G^[2] s := ValuationCondition.powBoundInProof_7 hG s
    have hmapSpan : (G^[2] s)! ≤ G^[3] s := ValuationCondition.factorialLeExp hG le_rfl
    have hK : K₁ * K₂ ≤ G^[5] s := by
      have hk1Impl : K₁ ≤ (G^[2] s)! := hK₁ ▸ Nat.le_mul_of_pos_left K₁ hN₁
      have hk2Impl : K₂ ≤ (G^[2] s)! := hK₂ ▸ Nat.le_mul_of_pos_left K₂ hN₂
      exact (Nat.mul_le_mul hk1Impl hk2Impl).trans ((ValuationCondition.mulLeMax hG hmapSpan hmapSpan).trans (h5 4 (by norm_num)))
    have h8Impl : 8 * s * s * s ≤ G^[5] s := by
      have a1 : 8 * s ≤ G^[3] s := ValuationCondition.mulLeMax hG (by omega) (ValuationCondition.bLePow hG 2 s)
      have a2 : 8 * s * s ≤ G^[4] s := ValuationCondition.mulLeMax hG a1 (ValuationCondition.bLePow hG 3 s)
      exact ValuationCondition.mulLeMax hG a2 (ValuationCondition.bLePow hG 4 s)
    have absDiv : s ≤ G^[5] s := ValuationCondition.bLePow hG 5 s
    have hV : 6 * G^[5] s ≤ G^[6] s := by
      have h6Impl : 6 ≤ G^[5] s := by have := h5 2 (by norm_num); omega
      exact (Nat.mul_le_mul_right _ h6Impl).trans (ValuationCondition.mulLeMax hG le_rfl le_rfl)
    have hBoundedDegreeEqBy_11 : ∀ x, Bounded (G^[6] s) (term x) := by
      intro x
      have he : 8 * M * (n x.1 x.2.1 x.2.2 % M) * s ≤ G^[5] s := by
        have hNLeAdd : n x.1 x.2.1 x.2.2 % M ≤ s := (Nat.mod_lt _ hM).le.trans hMs
        refine le_trans ?_ h8Impl
        gcongr
      have hb := boundedDegree_25 (boundedDegree_25 (boundedDegree_25 (boundedDegreeMvPolynomial_112 (σ := T.cone.θ ⊕ T.cone.η) (K₁ * K₂))
        (hU₁ x.1)) (hU₂ x.2.1)) (boundedDegree_25 (boundedDegree_25 (boundedDegree_28 hs.formsImpl.2.2.2
          (8 * M * (n x.1 x.2.1 x.2.2 % M))) (boundedDegreeMvPolynomial_59 (Sum.inl (T.hConeEquiv.symm (q x.1 x.2.1 x.2.2).2.2.1))))
          (hs.formsImpl.2.1 (Function.update E j (q x.1 x.2.1 x.2.2).2.2.2)))
      refine boundedDegree_15 ?_ hb
      have := h5 2 (by norm_num)
      omega
    have hcard : Fintype.card (CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × ArithmeticAbelianHeightsCarrier_4 g) ≤ G^[6] s := by
      have algebraMapInProof_149 : card (ArithmeticAbelianHeightsCarrier_4 g) = 2 * (2 ^ g * 2 ^ g) := by simp [ArithmeticAbelianHeightsCarrier_4]
      rw [Fintype.card_prod (CharZeroDerivationRankGermData g M), Fintype.card_prod (CharZeroDerivationRankGermData g M) (ArithmeticAbelianHeightsCarrier_4 g), algebraMapInProof_149]
      have b1Impl : 2 ^ g ≤ G^[1] s := (pow_le_pow_right₀ (by norm_num) hgs).trans (ValuationCondition.powLeExp hG le_rfl)
      have b2Impl : 2 ^ g * 2 ^ g ≤ G^[2] s := ValuationCondition.mulLeMax hG b1Impl b1Impl
      have b3Impl : 2 * (2 ^ g * 2 ^ g) ≤ G^[3] s := ValuationCondition.mulLeMax hG (by omega) b2Impl
      have b4Impl : card (CharZeroDerivationRankGermData g M) * (2 * (2 ^ g * 2 ^ g)) ≤ G^[4] s :=
        ValuationCondition.mulLeMax hG (hcc.trans (ValuationCondition.bLePow hG 3 s)) b3Impl
      have pointSubmoduleLePow : card (CharZeroDerivationRankGermData g M) * (card (CharZeroDerivationRankGermData g M) * (2 * (2 ^ g * 2 ^ g))) ≤ G^[5] s :=
        ValuationCondition.mulLeMax hG (hcc.trans (ValuationCondition.bLePow hG 4 s)) b4Impl
      exact pointSubmoduleLePow.trans (ValuationCondition.powLeSize hG (show 5 ≤ 6 by norm_num) le_rfl)
    exact boundedDegree_15 (ValuationCondition.add_memInProof hG le_rfl hcard) (boundedDegreeMembership_7 _ fun x => boundedDegree_94 _ (hBoundedDegreeEqBy_11 x))
  · have hF : ((2 ^ g * ((G^[2] s)!) ^ 2 : ℕ) : SubalgebraOpensCarrier g) = ((K₁ * K₂ : ℕ) : SubalgebraOpensCarrier g) * N₁ * N₂ * 2 ^ g := by
      have h : ((G^[2] s)!) ^ 2 = N₁ * K₁ * (N₂ * K₂) := by rw [sq, ← hK₁, ← hK₂]
      rw [h]
      push_cast
      ring
    have hcd : ∀ c d, ((K₁ * K₂ : ℕ) : SubalgebraOpensCarrier g) *
        (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (U₁ c)) *
          (if ArithmeticAbelianHeightsCondition_16 c a then subalgebraOpens_7 g (expInProof_5 M c) else 0)) *
        (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (U₂ d)) *
          (if ArithmeticAbelianHeightsCondition_16 d r₂ then subalgebraOpens_7 g (expInProof_5 M d) else 0)) *
        ((2 : SubalgebraOpensCarrier g) ^ g * (algebraMapSubalgebraOpens M b * P.field E j (algebraMapSubalgebraOpens M a) -
            algebraMapSubalgebraOpens M a * P.field E j (algebraMapSubalgebraOpens M b))) =
        ∑ i, if ArithmeticAbelianHeightsCondition_16 c a ∧ ArithmeticAbelianHeightsCondition_16 d r₂ then
          algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (term (c, d, i))) *
            algebraMapSubalgebraOpens M (q c d i).1 * algebraMapSubalgebraOpens M (q c d i).2.1 else 0 := by
      intro c d
      by_cases hc : ArithmeticAbelianHeightsCondition_16 c a
      · by_cases hd : ArithmeticAbelianHeightsCondition_16 d r₂
        · simp only [hc, hd, and_self, ↓reduceIte]
          have h := hq c d hc hd
          calc _ = ((K₁ * K₂ : ℕ) : SubalgebraOpensCarrier g) *
                algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (U₁ c)) *
                algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (U₂ d)) *
                ((2 : SubalgebraOpensCarrier g) ^ g * subalgebraOpens_7 g (expInProof_5 M c) * subalgebraOpens_7 g (expInProof_5 M d) *
                  (algebraMapSubalgebraOpens M b * P.field E j (algebraMapSubalgebraOpens M a) -
                    algebraMapSubalgebraOpens M a * P.field E j (algebraMapSubalgebraOpens M b))) := by ring
            _ = _ := by
              rw [h, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [htermImpl, map_mul, map_natCast]
              ring
        · simp [hd]
      · simp [hc]
    calc _ = ((K₁ * K₂ : ℕ) : SubalgebraOpensCarrier g) *
          ((N₁ : SubalgebraOpensCarrier g) * algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k))) *
          ((N₂ : SubalgebraOpensCarrier g) * algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k))) *
          ((2 : SubalgebraOpensCarrier g) ^ g * (algebraMapSubalgebraOpens M b * P.field E j (algebraMapSubalgebraOpens M a) -
            algebraMapSubalgebraOpens M a * P.field E j (algebraMapSubalgebraOpens M b))) := by
          rw [hF]
          ring
      _ = ∑ c, ∑ d, ∑ i, if ArithmeticAbelianHeightsCondition_16 c a ∧ ArithmeticAbelianHeightsCondition_16 d r₂ then
          algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (term (c, d, i))) *
            algebraMapSubalgebraOpens M (q c d i).1 * algebraMapSubalgebraOpens M (q c d i).2.1 else 0 := by
          rw [hch₁, hch₂, mul_assoc ((K₁ * K₂ : ℕ) : SubalgebraOpensCarrier g), Finset.sum_mul_sum, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← hcd c d]
          ring
      _ = _ := by
          have hl := sumIdentity_470 (Ideal.Quotient.mk T.cone.I) (algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g))
            (fun x : CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M × ArithmeticAbelianHeightsCarrier_4 g =>
              ArithmeticAbelianHeightsCondition_16 x.1 a ∧ ArithmeticAbelianHeightsCondition_16 x.2.1 r₂)
            (fun x => ((q x.1 x.2.1 x.2.2).1, (q x.1 x.2.1 x.2.2).2.1)) term
            (fun p => algebraMapSubalgebraOpens M p.1 * algebraMapSubalgebraOpens M p.2)
          beta_reduce at hl
          simp only [mul_assoc] at hl ⊢
          rw [hl, Fintype.sum_prod_type]
          simp only [Fintype.sum_prod_type]

end Arithmetic.AbelianHeights.SizedThetaPresentations
