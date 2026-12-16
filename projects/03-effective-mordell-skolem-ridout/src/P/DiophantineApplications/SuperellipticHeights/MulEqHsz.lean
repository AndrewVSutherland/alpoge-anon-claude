module
public import P.DiophantineApplications.SuperellipticHeights.NatDegreeSumLeOfForallLeHPdeg
import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

noncomputable section
namespace Corollaries.Curves.ModEqZeroIsUnitIffDegreeEqZeroTheory
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

section FilterCondition
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

structure NumberFieldDerivationIndepMulEqData (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
    (M n c : ℕ) (A : ℝ) where
  x : K
  b : Fin M → K
  T : Fin M → Fin M → Fin M → F[X]
  δ : Derivation F K K
  ε : F
  Q : F[X]
  e : Option (Fin M) → Fin M → F[X]
  indep : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0
  mul_eq : ∀ l l', b l * b l' = ∑ a, aeval x (T l l' a) * b a
  polynomialEqMul : δ x = algebraMap F K ε
  ε_eq : ε = 1 ∨ ε = -1
  valueNeZero_77 : Q ≠ 0
  fderivEqElim : ∀ i, aeval x Q * i.elim 1 (fun l => δ (b l)) = ∑ a, aeval x (e i a) * b a
  mulEq_4 : ∀ l l' a, NatDegreeCoeffCondition_10 n (c * A) (T l l' a)
  mulEq_3 : NatDegreeCoeffCondition_10 n (c * A) Q
  mulEq_2 : ∀ i a, NatDegreeCoeffCondition_10 n (c * A) (e i a)

def NumberFieldDerivationIndepMulEqData.v {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A) (i : Option (Fin M)) : K :=
  i.elim 1 fun l => 𝓒.δ (𝓒.b l)

def hformHchart (M n c : ℕ) : ℕ := (M + n + c + 2) ^ 20


theorem NatDegreeCoeffCondition_10.idealQuotient_3 {p : F[X]} {d d' β K K' k k' : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : NatDegreeCoeffCondition_10 d (((K * β ^ k : ℕ) : ℝ) * A) p) (hd : d ≤ d') (hK : K ≤ K') (hk : k ≤ k')
    (hβ : 1 ≤ β) : NatDegreeCoeffCondition_10 d' (((K' * β ^ k' : ℕ) : ℝ) * A) p := by
  refine hp.mono hd (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast Nat.mul_le_mul hK (Nat.pow_le_pow_right hβ hk)

theorem NatDegreeCoeffCondition_10.castAddNatAdd_2 {p p' : F[X]} {n β j j' K K' k : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hn : n ≤ β) (hβ : 1 ≤ β) (hp : NatDegreeCoeffCondition_10 (j * n) (((K * β ^ k : ℕ) : ℝ) * A) p)
    (hp' : NatDegreeCoeffCondition_10 (j' * n) (((K' * β ^ k : ℕ) : ℝ) * A) p') :
    NatDegreeCoeffCondition_10 ((j + j') * n) ((((j + j' + 1) * (K + K' + 1) * β ^ (k + 1) : ℕ) : ℝ) * A)
      (p * p') := by
  refine (natDegreeMulLeAddLeAdd hA hp hp').mono (by rw [add_mul])
    (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have hIntermediateFieldEqBy_2 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h1 : j * n + j' * n + 1 ≤ (j + j' + 1) * β := by nlinarith
  have h2 : K * β ^ k + K' * β ^ k + 1 ≤ (K + K' + 1) * β ^ k := by nlinarith
  have h3 := Nat.mul_le_mul h1 h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem NatDegreeCoeffCondition_10.sumMembership_66 {ι : Type} (s : Finset ι) (p : ι → F[X]) {d β K k : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hs : s.card ≤ β) (hβ : 1 ≤ β)
    (hp : ∀ i ∈ s, NatDegreeCoeffCondition_10 d (((K * β ^ k : ℕ) : ℝ) * A) (p i)) :
    NatDegreeCoeffCondition_10 d ((((K + 1) * β ^ (k + 1) : ℕ) : ℝ) * A) (∑ i ∈ s, p i) := by
  refine (cardMembership_18 s p hA hp).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have hIntermediateFieldEqBy_2 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h2 : K * β ^ k + 1 ≤ (K + 1) * β ^ k := by nlinarith
  have h3 := Nat.mul_le_mul hs h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem NatDegreeCoeffCondition_10.derivativeInProof_16 {p : F[X]} {n β K k : ℕ} {A : ℝ} (hA : 1 ≤ A) (hn : n ≤ β)
    (hβ : 1 ≤ β) (hp : NatDegreeCoeffCondition_10 (1 * n) (((K * β ^ k : ℕ) : ℝ) * A) p) :
    NatDegreeCoeffCondition_10 (1 * n) ((((K + 1) * β ^ (k + 1) : ℕ) : ℝ) * A) (derivative p) := by
  refine (derivativeInProof_15 hA hp).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have hIntermediateFieldEqBy_2 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h2 : K * β ^ k + 1 ≤ (K + 1) * β ^ k := by nlinarith
  have h1 : 1 * n ≤ β := by omega
  have h3 := Nat.mul_le_mul h1 h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem NatDegreeCoeffCondition_10.hpMono {p p' : F[X]} {d β K k : ℕ} {A : ℝ} (hA : 1 ≤ A) (hβ : 1 ≤ β)
    (hp : NatDegreeCoeffCondition_10 d (((K * β ^ k : ℕ) : ℝ) * A) p)
    (hp' : NatDegreeCoeffCondition_10 d (((K * β ^ k : ℕ) : ℝ) * A) p') :
    NatDegreeCoeffCondition_10 d ((((2 * K + 2) * β ^ k : ℕ) : ℝ) * A) (p - p') := by
  refine (logNatDegreeSubLe hA hp hp').mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have hIntermediateFieldEqBy_2 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have : 2 * (K * β ^ k + 1) ≤ (2 * K + 2) * β ^ k := by nlinarith
  exact_mod_cast this

theorem NatDegreeCoeffCondition_10.monoMulLeMulOfNonnegRight {p : F[X]} {d d' β K k e : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : NatDegreeCoeffCondition_10 d (((K * β ^ k : ℕ) : ℝ) * A) p) (hd : d ≤ d') (castHomIdentity : k ≤ e)
    (hK : K ≤ 3 ^ (e - k)) (hβ : 3 ≤ β) : NatDegreeCoeffCondition_10 d' (((β ^ e : ℕ) : ℝ) * A) p := by
  refine hp.mono hd (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h1 : K ≤ β ^ (e - k) := hK.trans (Nat.pow_le_pow_left hβ _)
  have h2 : K * β ^ k ≤ β ^ (e - k) * β ^ k := Nat.mul_le_mul_right _ h1
  rw [← pow_add, Nat.sub_add_cancel castHomIdentity] at h2
  exact_mod_cast h2

theorem NatDegreeCoeffCondition_10.mulEq_5 {p : F[X]} {d : ℕ} {h : ℝ} {ε : F} (hε : ε = 1 ∨ ε = -1)
    (hp : NatDegreeCoeffCondition_10 d h p) : NatDegreeCoeffCondition_10 d h (C ε * p) := by
  rcases hε with rfl | rfl
  · simpa using hp
  · simpa using natDegreeNegCoeffNeg_2 hp

theorem NatDegreeCoeffCondition_12.mono {x : K} {M : ℕ} {b : Fin M → K} {n n' : ℕ} {h h' : ℝ} {ι : Type}
    [Fintype ι] {v : ι → K} {f : K} (hs : NatDegreeCoeffCondition_12 F x b n h v f) (hn : n ≤ n') (hh : h ≤ h') :
    NatDegreeCoeffCondition_12 F x b n' h' v f := by
  obtain ⟨c, hc, rfl⟩ := hs
  exact ⟨c, fun l i => ⟨(hc l i).1.trans hn, fun j => ((hc l i).2 j).trans hh⟩, rfl⟩

def NumberFieldDerivationIndepMulEqData.E1Impl {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A) (i : Option (Fin M))
    (l a : Fin M) : F[X] := ∑ a', 𝓒.e i a' * 𝓒.T l a' a

theorem NumberFieldDerivationIndepMulEqData.aevalIdentity_464 {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A)
    (i : Option (Fin M)) (l : Fin M) :
    aeval 𝓒.x 𝓒.Q * (𝓒.b l * 𝓒.v i) = ∑ a, aeval 𝓒.x (𝓒.E1Impl i l a) * 𝓒.b a := by
  have he : aeval 𝓒.x 𝓒.Q * 𝓒.v i = ∑ a, aeval 𝓒.x (𝓒.e i a) * 𝓒.b a := 𝓒.fderivEqElim i
  calc aeval 𝓒.x 𝓒.Q * (𝓒.b l * 𝓒.v i) = 𝓒.b l * (aeval 𝓒.x 𝓒.Q * 𝓒.v i) := by ring
    _ = ∑ a', aeval 𝓒.x (𝓒.e i a') * (𝓒.b l * 𝓒.b a') := by
        rw [he, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a', ∑ a, aeval 𝓒.x (𝓒.e i a') * aeval 𝓒.x (𝓒.T l a' a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [𝓒.mul_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, aeval 𝓒.x (𝓒.E1Impl i l a) * 𝓒.b a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [NumberFieldDerivationIndepMulEqData.E1Impl, map_sum, map_mul, Finset.sum_mul]

def NumberFieldDerivationIndepMulEqData.polynomialIdentity_2 {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A) (P : Fin M → F[X])
    (i : Option (Fin M)) (a : Fin M) : F[X] := ∑ a₁, P a₁ * 𝓒.E1Impl i a₁ a

theorem NumberFieldDerivationIndepMulEqData.coneIdentity_11 {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A)
    (P : Fin M → F[X]) (i : Option (Fin M)) :
    aeval 𝓒.x 𝓒.Q * ((∑ a, aeval 𝓒.x (P a) * 𝓒.b a) * 𝓒.v i) =
      ∑ a, aeval 𝓒.x (𝓒.polynomialIdentity_2 P i a) * 𝓒.b a := by
  calc _ = ∑ a₁, aeval 𝓒.x (P a₁) * (aeval 𝓒.x 𝓒.Q * (𝓒.b a₁ * 𝓒.v i)) := by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a₁, ∑ a, aeval 𝓒.x (P a₁) * aeval 𝓒.x (𝓒.E1Impl i a₁ a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [𝓒.aevalIdentity_464, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [NumberFieldDerivationIndepMulEqData.polynomialIdentity_2, map_sum, map_mul, Finset.sum_mul]

def NumberFieldDerivationIndepMulEqData.E3 {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A)
    (i : Option (Fin M) × Option (Fin M) × Option (Fin M)) (l : Fin M) : Fin M → F[X] :=
  𝓒.polynomialIdentity_2 (𝓒.polynomialIdentity_2 (𝓒.E1Impl i.1 l) i.2.1) i.2.2

theorem NumberFieldDerivationIndepMulEqData.aevalIdentity_487 {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A)
    (i : Option (Fin M) × Option (Fin M) × Option (Fin M)) (l : Fin M) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q * 𝓒.Q) * (𝓒.b l * corollariesCurves_4 𝓒.v i) =
      ∑ a, aeval 𝓒.x (𝓒.E3 i l a) * 𝓒.b a := by
  rw [NumberFieldDerivationIndepMulEqData.E3, ← 𝓒.coneIdentity_11, ← 𝓒.coneIdentity_11, ← 𝓒.aevalIdentity_464]
  simp only [corollariesCurves_4, map_mul]; ring

def NumberFieldDerivationIndepMulEqData.derivativeInProof_24 {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A)
    (P : Fin M → F[X]) (a : Fin M) : F[X] :=
  C 𝓒.ε * (𝓒.Q * derivative (P a) - derivative 𝓒.Q * P a) + ∑ l, P l * 𝓒.e (some l) a

theorem NumberFieldDerivationIndepMulEqData.aevalIdentity_449 {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A)
    (σ : K) (P : Fin M → F[X]) (hσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (P a) * 𝓒.b a) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q) * 𝓒.δ σ = ∑ a, aeval 𝓒.x (𝓒.derivativeInProof_24 P a) * 𝓒.b a := by
  have hd : ∀ p : F[X], 𝓒.δ (aeval 𝓒.x p) = aeval 𝓒.x (derivative p) * algebraMap F K 𝓒.ε := by
    intro p; rw [Derivation.map_aeval, 𝓒.polynomialEqMul, smul_eq_mul]
  have he : ∀ l, aeval 𝓒.x 𝓒.Q * 𝓒.δ (𝓒.b l) = ∑ a, aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a :=
    fun l => 𝓒.fderivEqElim (some l)
  have h1 := congrArg 𝓒.δ hσ
  simp only [Derivation.leibniz, map_sum, smul_eq_mul, hd] at h1
  have hs1 : ∑ a, (aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a) +
      𝓒.b a * (aeval 𝓒.x (derivative (P a)) * algebraMap F K 𝓒.ε)) =
      (∑ a, aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a)) +
        (∑ a, aeval 𝓒.x (derivative (P a)) * 𝓒.b a) * algebraMap F K 𝓒.ε := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs1] at h1
  have hl : ∀ l, aeval 𝓒.x 𝓒.Q * (aeval 𝓒.x (P l) * 𝓒.δ (𝓒.b l)) =
      ∑ a, aeval 𝓒.x (P l) * aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a := by
    intro l
    rw [mul_left_comm, he l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : ∑ a, aeval 𝓒.x (𝓒.derivativeInProof_24 P a) * 𝓒.b a =
      algebraMap F K 𝓒.ε * aeval 𝓒.x 𝓒.Q * (∑ a, aeval 𝓒.x (derivative (P a)) * 𝓒.b a) -
        algebraMap F K 𝓒.ε * aeval 𝓒.x (derivative 𝓒.Q) * (∑ a, aeval 𝓒.x (P a) * 𝓒.b a) +
        aeval 𝓒.x 𝓒.Q * ∑ a, aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a) := by
    rw [Finset.mul_sum (a := aeval 𝓒.x 𝓒.Q), Finset.sum_congr rfl fun l _ => hl l,
      Finset.sum_comm (f := fun l a => aeval 𝓒.x (P l) * aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [NumberFieldDerivationIndepMulEqData.derivativeInProof_24, map_add, map_mul, map_sub, map_sum, aeval_C]
    rw [add_mul, Finset.sum_mul]
    ring
  rw [hR, map_mul]
  linear_combination aeval 𝓒.x 𝓒.Q * h1 -
    (aeval 𝓒.x (derivative 𝓒.Q) * algebraMap F K 𝓒.ε) * hσ

def NumberFieldDerivationIndepMulEqData.mulEq {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A)
    (P P' : Fin M → F[X]) (a : Fin M) : F[X] :=
  ∑ l, ∑ l', P l * P' l' * 𝓒.T l l' a

theorem NumberFieldDerivationIndepMulEqData.aevalIdentity_463 {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A)
    (P P' : Fin M → F[X]) :
    (∑ a, aeval 𝓒.x (P a) * 𝓒.b a) * (∑ a, aeval 𝓒.x (P' a) * 𝓒.b a) =
      ∑ a, aeval 𝓒.x (𝓒.mulEq P P' a) * 𝓒.b a := by
  calc _ = ∑ l, ∑ l', aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * (𝓒.b l * 𝓒.b l') := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, ∑ l', ∑ a,
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [𝓒.mul_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, ∑ a, ∑ l',
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ l, ∑ l',
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a :=
        Finset.sum_comm
    _ = _ := by simp only [NumberFieldDerivationIndepMulEqData.mulEq, map_sum, map_mul, Finset.sum_mul]

def NumberFieldDerivationIndepMulEqData.derivativeInProof_29 {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A)
    (P P' : Fin M → F[X]) (a : Fin M) : F[X] :=
  𝓒.mulEq P (𝓒.derivativeInProof_24 P') a - 𝓒.mulEq P' (𝓒.derivativeInProof_24 P) a

theorem NumberFieldDerivationIndepMulEqData.aevalIdentity_664 {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A)
    (σ σ' : K) (P P' : Fin M → F[X])
    (hσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (P a) * 𝓒.b a)
    (hσ' : aeval 𝓒.x 𝓒.Q * σ' = ∑ a, aeval 𝓒.x (P' a) * 𝓒.b a) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q * 𝓒.Q) * (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) =
      ∑ a, aeval 𝓒.x (𝓒.derivativeInProof_29 P P' a) * 𝓒.b a := by
  have e1 := 𝓒.aevalIdentity_463 P (𝓒.derivativeInProof_24 P')
  have e2 := 𝓒.aevalIdentity_463 P' (𝓒.derivativeInProof_24 P)
  rw [← hσ, ← 𝓒.aevalIdentity_449 σ' P' hσ'] at e1
  rw [← hσ', ← 𝓒.aevalIdentity_449 σ P hσ] at e2
  simp only [NumberFieldDerivationIndepMulEqData.derivativeInProof_29, map_sub, sub_mul, Finset.sum_sub_distrib, ← e1, ← e2,
    map_mul]
  ring

theorem NatDegreeCoeffCondition_10.monoMulLeMulOfNonnegRight_2 {p : F[X]} {n c β : ℕ} {A : ℝ} (hA : 1 ≤ A) (hc : c ≤ β)
    (hp : NatDegreeCoeffCondition_10 n (c * A) p) : NatDegreeCoeffCondition_10 (1 * n) (((1 * β ^ 1 : ℕ) : ℝ) * A) p :=
  hp.mono (by omega) (mul_le_mul_of_nonneg_right (by exact_mod_cast (by simpa using hc))
    (by linarith))

theorem NumberFieldDerivationIndepMulEqData.sumMembershipUniv {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A) (hA : 1 ≤ A)
    (i : Option (Fin M)) (l a : Fin M) :
    NatDegreeCoeffCondition_10 (2 * n) (((10 * (M + n + c + 2) ^ 3 : ℕ) : ℝ) * A) (𝓒.E1Impl i l a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have h := NatDegreeCoeffCondition_10.sumMembership_66 (β := M + n + c + 2) Finset.univ
    (fun a' => 𝓒.e i a' * 𝓒.T l a' a) hA (by simp; omega) hβ
    (fun a' _ => NatDegreeCoeffCondition_10.castAddNatAdd_2 hA (by omega) hβ ((𝓒.mulEq_2 i a').monoMulLeMulOfNonnegRight_2 hA (by omega))
      ((𝓒.mulEq_4 l a' a).monoMulLeMulOfNonnegRight_2 hA (by omega)))
  exact h.idealQuotient_3 hA (by omega) (by norm_num) (by norm_num) hβ

theorem NumberFieldDerivationIndepMulEqData.polynomialIdentity_189 {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A) (hA : 1 ≤ A)
    {P : Fin M → F[X]} {j K k : ℕ} (hk : 3 ≤ k)
    (hP : ∀ a, NatDegreeCoeffCondition_10 (j * n) (((K * (M + n + c + 2) ^ k : ℕ) : ℝ) * A) (P a))
    (i : Option (Fin M)) (a : Fin M) :
    NatDegreeCoeffCondition_10 ((j + 2) * n)
      (((((j + 2 + 1) * (K + 10 + 1) + 1) * (M + n + c + 2) ^ (k + 1 + 1) : ℕ) : ℝ) * A)
      (𝓒.polynomialIdentity_2 P i a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  exact NatDegreeCoeffCondition_10.sumMembership_66 (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
    (fun a₁ _ => NatDegreeCoeffCondition_10.castAddNatAdd_2 hA (by omega) hβ (hP a₁)
      ((𝓒.sumMembershipUniv hA i a₁ a).idealQuotient_3 hA le_rfl le_rfl hk hβ))

theorem NumberFieldDerivationIndepMulEqData.derivativeInProof_18 {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A)
    (hA : 1 ≤ A) {P : Fin M → F[X]} (hP : ∀ a, NatDegreeCoeffCondition_10 n (c * A) (P a)) (a : Fin M) :
    NatDegreeCoeffCondition_10 (2 * n) (((54 * (M + n + c + 2) ^ 3 : ℕ) : ℝ) * A) (𝓒.derivativeInProof_24 P a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  have hP1 := fun a => (hP a).monoMulLeMulOfNonnegRight_2 hA hc
  have IsNoetherianRingIsAlgebraicCondition := 𝓒.mulEq_3.monoMulLeMulOfNonnegRight_2 hA hc
  have valuationSubringInProof_4 := IsNoetherianRingIsAlgebraicCondition.idealQuotient_3 hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ
  have BinaryPolynomialImpl := (hP1 a).idealQuotient_3 hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ
  have derivationSubmodule := ((hP1 a).derivativeInProof_16 hA hn hβ).idealQuotient_3 hA le_rfl (le_refl 2) (le_refl 2) hβ
  have matrixLog_2 := (IsNoetherianRingIsAlgebraicCondition.derivativeInProof_16 hA hn hβ).idealQuotient_3 hA le_rfl (le_refl 2) (le_refl 2) hβ
  have m1 := (NatDegreeCoeffCondition_10.castAddNatAdd_2 hA hn hβ valuationSubringInProof_4 derivationSubmodule).idealQuotient_3 hA (d' := 2 * n) (K' := 12) (k' := 3)
    (by omega) (by norm_num) (by norm_num) hβ
  have prodEqMul := (NatDegreeCoeffCondition_10.castAddNatAdd_2 hA hn hβ matrixLog_2 BinaryPolynomialImpl).idealQuotient_3 hA (d' := 2 * n) (K' := 12) (k' := 3)
    (by omega) (by norm_num) (by norm_num) hβ
  have A1 := NatDegreeCoeffCondition_10.mulEq_5 𝓒.ε_eq (NatDegreeCoeffCondition_10.hpMono hA hβ m1 prodEqMul)
  have A2 := (NatDegreeCoeffCondition_10.sumMembership_66 (β := M + n + c + 2) Finset.univ
    (fun l => P l * 𝓒.e (some l) a) hA (by simp; omega) hβ
    (fun l _ => NatDegreeCoeffCondition_10.castAddNatAdd_2 hA hn hβ (hP1 l)
      ((𝓒.mulEq_2 (some l) a).monoMulLeMulOfNonnegRight_2 hA hc))).idealQuotient_3 hA (d' := 2 * n) (K' := 12 * 2 + 2)
        (k' := 3) (by omega) (by norm_num) (by norm_num) hβ
  have h := NatDegreeCoeffCondition_10.hpMono hA hβ A1 (natDegreeNegCoeffNeg_2 A2)
  simp only [NumberFieldDerivationIndepMulEqData.derivativeInProof_24]
  rw [← sub_neg_eq_add]
  exact h.idealQuotient_3 hA le_rfl (by norm_num) le_rfl hβ

theorem NumberFieldDerivationIndepMulEqData.derivativeInProof_31 {M n c : ℕ} {A : ℝ} (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A)
    (hA : 1 ≤ A) {P P' : Fin M → F[X]} (hP : ∀ a, NatDegreeCoeffCondition_10 n (c * A) (P a))
    (hP' : ∀ a, NatDegreeCoeffCondition_10 n (c * A) (P' a)) (a : Fin M) :
    NatDegreeCoeffCondition_10 (4 * n) (((2266 * (M + n + c + 2) ^ 7 : ℕ) : ℝ) * A) (𝓒.derivativeInProof_29 P P' a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  have hmul : ∀ {R R' : Fin M → F[X]}, (∀ a, NatDegreeCoeffCondition_10 n (c * A) (R a)) →
      (∀ a, NatDegreeCoeffCondition_10 n (c * A) (R' a)) →
      NatDegreeCoeffCondition_10 (4 * n) (((1132 * (M + n + c + 2) ^ 7 : ℕ) : ℝ) * A)
        (𝓒.mulEq R (𝓒.derivativeInProof_24 R') a) := by
    intro R R' hR hR'
    have h := NatDegreeCoeffCondition_10.sumMembership_66 (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
      (fun l _ => NatDegreeCoeffCondition_10.sumMembership_66 (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
        (fun l' _ => NatDegreeCoeffCondition_10.castAddNatAdd_2 hA hn hβ
          ((NatDegreeCoeffCondition_10.castAddNatAdd_2 hA hn hβ
            (((hR l).monoMulLeMulOfNonnegRight_2 hA hc).idealQuotient_3 hA le_rfl (le_refl 1) (show 1 ≤ 3 by norm_num) hβ)
            (𝓒.derivativeInProof_18 hA hR' l')).idealQuotient_3 hA (d' := 3 * n) (K' := 224) (k' := 4)
              (by omega) (by norm_num) (by norm_num) hβ)
          (((𝓒.mulEq_4 l l' a).monoMulLeMulOfNonnegRight_2 hA hc).idealQuotient_3 hA le_rfl (le_refl 1)
            (show 1 ≤ 4 by norm_num) hβ)))
    exact h.idealQuotient_3 hA (by omega) (by norm_num) (by norm_num) hβ
  exact (NatDegreeCoeffCondition_10.hpMono hA hβ (hmul hP hP') (hmul hP' hP)).idealQuotient_3 hA le_rfl (by norm_num)
    le_rfl hβ

theorem powBoundInProof_1262 {S c' Z : ℕ} {A : ℝ} (hA : 1 ≤ A) (hS : S ≤ Z + 2) (hc : c' ≤ Z) :
    ((S ^ S : ℕ) : ℝ) * (1 + (c' : ℝ) * A) ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + (Z : ℝ) * A) := by
  have h1 : S ^ S ≤ (Z + 2) ^ (Z + 2) :=
    (Nat.pow_le_pow_left hS S).trans (Nat.pow_le_pow_right (by omega) hS)
  have h2 : (c' : ℝ) * A ≤ (Z : ℝ) * A :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith)
  have h3 : (0 : ℝ) ≤ (c' : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact mul_le_mul (by exact_mod_cast h1) (by linarith) (by linarith) (by positivity)

theorem mulLePow_123 {M n β : ℕ} (hM : M + 1 ≤ β) (hn : n ≤ β) (hCBound_5 : 3 ≤ β) :
    2 * (2 * n) ≤ β ^ 20 ∧
      M * (3 * (2 * n) + 1) + M * (M + 1) * (2 * (2 * n) + 1) + 2 ≤ β ^ 20 + 2 ∧
      β ^ 6 ≤ β ^ 20 := by
  have hβ : 1 ≤ β := by omega
  have depInProof_132 : 32 ≤ β ^ 17 := le_trans (by norm_num) (Nat.pow_le_pow_left hCBound_5 17)
  have hZImpl : 32 * β ^ 3 ≤ β ^ 20 := by
    have := Nat.mul_le_mul_right (β ^ 3) depInProof_132
    rwa [← pow_add] at this
  have hb1 : β ≤ β ^ 3 := by
    calc β = β ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have hb2 : β * β ≤ β ^ 3 := by
    calc β * β = β ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have h1 : M * (3 * (2 * n) + 1) ≤ β * (7 * β) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * (M + 1) * (2 * (2 * n) + 1) ≤ β * β * (5 * β) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hM) (by omega)
  have h3 : β * β * (5 * β) = 5 * β ^ 3 := by ring
  have h4 : β * (7 * β) = 7 * (β * β) := by ring
  refine ⟨by linarith, by linarith, Nat.pow_le_pow_right hβ (by norm_num)⟩

theorem mulLePow_103 {M n β : ℕ} (hM : M + 1 ≤ β) (hn : n ≤ β) (hCBound_5 : 3 ≤ β) :
    2 * (6 * n) ≤ β ^ 20 ∧
      M * (3 * (6 * n) + 1) + M * ((M + 1) * ((M + 1) * (M + 1))) * (2 * (6 * n) + 1) + 2 ≤
        β ^ 20 + 2 ∧ β ^ 15 ≤ β ^ 20 := by
  have hβ : 1 ≤ β := by omega
  have depInProof_131 : 32 ≤ β ^ 15 := le_trans (by norm_num) (Nat.pow_le_pow_left hCBound_5 15)
  have hZImpl : 32 * β ^ 5 ≤ β ^ 20 := by
    have := Nat.mul_le_mul_right (β ^ 5) depInProof_131
    rwa [← pow_add] at this
  have hb1 : β ≤ β ^ 5 := by
    calc β = β ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have hb2 : β * β ≤ β ^ 5 := by
    calc β * β = β ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have h1 : M * (3 * (6 * n) + 1) ≤ β * (19 * β) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * ((M + 1) * ((M + 1) * (M + 1))) * (2 * (6 * n) + 1) ≤
      β * (β * (β * β)) * (13 * β) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hM (Nat.mul_le_mul hM hM)))
      (by omega)
  have h3 : β * (β * (β * β)) * (13 * β) = 13 * β ^ 5 := by ring
  have h4 : β * (19 * β) = 19 * (β * β) := by ring
  refine ⟨by linarith, by linarith, Nat.pow_le_pow_right hβ (by norm_num)⟩

theorem NumberFieldDerivationIndepMulEqData.hformHchart_2 (hS : NumberFieldMatrixCondition_22) {M n c : ℕ} {A : ℝ}
    (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A) (hA : 1 ≤ A) (hM : 0 < M) (σ : K) (finiteIndexInProof_40 : Fin M → F[X])
    (hfσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (finiteIndexInProof_40 a) * 𝓒.b a)
    (heightLeFinrank : ∀ a, NatDegreeCoeffCondition_10 n (c * A) (finiteIndexInProof_40 a)) (hex : ∃ n' h', NatDegreeCoeffCondition_12 F 𝓒.x 𝓒.b n' h' 𝓒.v σ) :
    NatDegreeCoeffCondition_12 F 𝓒.x 𝓒.b (hformHchart M n c)
      ((((hformHchart M n c + 2) ^ (hformHchart M n c + 2) : ℕ) : ℝ) *
        (1 + hformHchart M n c * A)) 𝓒.v σ := by
  have hCBound_5 : 3 ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  obtain ⟨n', h', C', -, hfC⟩ := hex
  have hgl := submoduleIdentity_47 hS 𝓒.x 𝓒.b 𝓒.indep hM 𝓒.v none rfl σ 𝓒.Q 𝓒.valueNeZero_77 𝓒.E1Impl finiteIndexInProof_40 (2 * n)
    ((M + n + c + 2) ^ 6) A hA
    ((𝓒.mulEq_3.monoMulLeMulOfNonnegRight_2 hA hc).monoMulLeMulOfNonnegRight hA (by omega) (by norm_num) (by norm_num) hCBound_5)
    (fun i l a => (𝓒.sumMembershipUniv hA i l a).monoMulLeMulOfNonnegRight hA le_rfl (by norm_num) (by norm_num) hCBound_5)
    (fun a => ((heightLeFinrank a).monoMulLeMulOfNonnegRight_2 hA hc).monoMulLeMulOfNonnegRight hA (by omega) (by norm_num) (by norm_num) hCBound_5)
    𝓒.aevalIdentity_464 hfσ ⟨C', hfC⟩
  obtain ⟨hd, hs, h6Impl⟩ := mulLePow_123 (M := M) (n := n) (β := M + n + c + 2) (by omega) (by omega)
    hCBound_5
  refine hgl.mono hd (powBoundInProof_1262 hA ?_ h6Impl)
  simpa only [Fintype.card_option, Fintype.card_fin, hformHchart] using hs

theorem NumberFieldDerivationIndepMulEqData.hformHchart_3 (hS : NumberFieldMatrixCondition_22) {M n c : ℕ} {A : ℝ}
    (𝓒 : NumberFieldDerivationIndepMulEqData F K M n c A) (hA : 1 ≤ A) (hM : 0 < M) (σ σ' : K) (finiteIndexInProof_40 mulEq_6 : Fin M → F[X])
    (hfσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (finiteIndexInProof_40 a) * 𝓒.b a)
    (hAevalIdentity_196 : aeval 𝓒.x 𝓒.Q * σ' = ∑ a, aeval 𝓒.x (mulEq_6 a) * 𝓒.b a)
    (heightLeFinrank : ∀ a, NatDegreeCoeffCondition_10 n (c * A) (finiteIndexInProof_40 a)) (hsz' : ∀ a, NatDegreeCoeffCondition_10 n (c * A) (mulEq_6 a))
    (hex : ∃ n' h', NatDegreeCoeffCondition_12 F 𝓒.x 𝓒.b n' h' (corollariesCurves_4 𝓒.v) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ)) :
    NatDegreeCoeffCondition_12 F 𝓒.x 𝓒.b (hformHchart M n c)
      ((((hformHchart M n c + 2) ^ (hformHchart M n c + 2) : ℕ) : ℝ) *
        (1 + hformHchart M n c * A)) (corollariesCurves_4 𝓒.v) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) := by
  have hCBound_5 : 3 ≤ M + n + c + 2 := by omega
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  obtain ⟨n', h', C', -, hfC⟩ := hex
  have q1Impl := 𝓒.mulEq_3.monoMulLeMulOfNonnegRight_2 hA hc
  have q2Impl := (NatDegreeCoeffCondition_10.castAddNatAdd_2 hA hn hβ q1Impl q1Impl).idealQuotient_3 hA (d' := 2 * n) (K' := 9) (k' := 2)
    (by omega) (by norm_num) (by norm_num) hβ
  have q3Impl := NatDegreeCoeffCondition_10.castAddNatAdd_2 hA hn hβ q2Impl
    (q1Impl.idealQuotient_3 hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ)
  have hMap_3 : ∀ i l a, NatDegreeCoeffCondition_10 (6 * n) ((((M + n + c + 2) ^ 15 : ℕ) : ℝ) * A) (𝓒.E3 i l a) := by
    intro i l a
    have s2 := 𝓒.polynomialIdentity_189 hA (le_refl 3) (fun a => 𝓒.sumMembershipUniv hA i.1 l a) i.2.1
    have s3Impl := 𝓒.polynomialIdentity_189 hA (by norm_num) s2 i.2.2 a
    exact s3Impl.monoMulLeMulOfNonnegRight hA (by omega) (by norm_num) (by norm_num) hCBound_5
  have hgl := submoduleIdentity_47 hS 𝓒.x 𝓒.b 𝓒.indep hM (corollariesCurves_4 𝓒.v) (none, none, none)
    (by simp [corollariesCurves_4, NumberFieldDerivationIndepMulEqData.v]) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) (𝓒.Q * 𝓒.Q * 𝓒.Q)
    (mul_ne_zero (mul_ne_zero 𝓒.valueNeZero_77 𝓒.valueNeZero_77) 𝓒.valueNeZero_77) 𝓒.E3 (𝓒.derivativeInProof_29 finiteIndexInProof_40 mulEq_6) (6 * n)
    ((M + n + c + 2) ^ 15) A hA
    (q3Impl.monoMulLeMulOfNonnegRight hA (by omega) (by norm_num) (by norm_num) hCBound_5) hMap_3
    (fun a => (𝓒.derivativeInProof_31 hA heightLeFinrank hsz' a).monoMulLeMulOfNonnegRight hA (by omega) (by norm_num)
      (by norm_num) hCBound_5)
    𝓒.aevalIdentity_487 (𝓒.aevalIdentity_664 σ σ' finiteIndexInProof_40 mulEq_6 hfσ hAevalIdentity_196) ⟨C', hfC⟩
  obtain ⟨hd, hs, depInProof_131⟩ := mulLePow_103 (M := M) (n := n) (β := M + n + c + 2) (by omega)
    (by omega) hCBound_5
  refine hgl.mono hd (powBoundInProof_1262 hA ?_ depInProof_131)
  simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, hformHchart] using hs

end FilterCondition

end Corollaries.Curves.ModEqZeroIsUnitIffDegreeEqZeroTheory
