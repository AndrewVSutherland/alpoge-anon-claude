module
public import P.AbcPolynomialMethod.BinaryFormValueBounds.SqrtConditionCondition
public import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def subfieldInProof_19 (p : ℕ) [Fact p.Prime] (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    Pt p (ArithmeticRothCarrier_2 R) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n) :=
  fun j => aeval (aevalIdentity p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p)) (mvPolynomialInProof_121 F R j)

def subfieldInProof_27 (p : ℕ) [Fact p.Prime] (n R : ℕ) :
    idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticRothCarrier R => n) :=
  rename fun v => (⟨(inlCastSucc R v.1.1, v.1.2), v.2⟩ : elimInr (fun _ : ArithmeticRothCarrier R => n))

def inlInProof_24 (R : ℕ) : ArithmeticRothCarrier R → ℝ := fun l => if l = Sum.inl 2 then 1 else 0

def MvPolynomialIsHomogeneousCondition_33 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (l k : ℕ), F.IsHomogeneous d → IsCoprime x y → l.Prime →
    (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ optionEquivLeftEqAeval_2 F x y → (l : ℤ) ^ k ∣ optionEquivLeftEqAeval_2 F 1 0

def PrimeNatAbsCondition : Prop :=
  ∀ a₀ y m : ℤ, a₀ ≠ 0 → y ≠ 0 → m ≠ 0 →
    (∀ l k : ℕ, l.Prime → (l : ℤ) ^ k ∣ y → (l : ℤ) ^ k ∣ m → (l : ℤ) ^ k ∣ a₀) →
    elimInr_12 a₀ y m * natAbsPrimeFactors_5 a₀ y m = y.natAbs ∧ natAbsPrimeFactors_5 a₀ y m ∣ a₀.natAbs ∧ natAbsPrimeFactors_4 a₀ y m ∣ m.natAbs ∧
      m.natAbs / natAbsPrimeFactors_4 a₀ y m ∣ a₀.natAbs ∧ Nat.Coprime (natAbsPrimeFactors_4 a₀ y m) (elimInr_12 a₀ y m)

def MinCondition_2 : Prop :=
  ∀ n r v : ℕ, 1 ≤ n → 2 ≤ r → n ≤ r → 1 ≤ v →
    toFunPowerSeries r v ≤ r ^ 2 ∧ subInProof_40 r v * toFunPowerSeries r v ≤ v ∧
      (v : ℝ) - ((subInProof_40 r v * (toFunPowerSeries r v - (n - 1)) : ℕ) : ℝ) ≤ ((min v (n - 1) : ℕ) : ℝ) + n * v / r

def MinConditionNatAbsCondition : Prop :=
  MinCondition_2 → ∀ (r : ℕ) (a₀ y m : ℤ), 2 ≤ r → m ≠ 0 →
    (∀ e, primeFactorsFilter_2 r e a₀ y m ^ e ∣ m.natAbs) ∧ (∀ e e', e ≠ e' → Nat.Coprime (primeFactorsFilter_2 r e a₀ y m) (primeFactorsFilter_2 r e' a₀ y m)) ∧
      ∀ e, Nat.Coprime (primeFactorsFilter_2 r e a₀ y m) (elimInr_12 a₀ y m)

def MinConditionLogCondition : Prop :=
  MinCondition_2 → ∀ (n r : ℕ) (a₀ y m : ℤ), 2 ≤ r → n ≤ r → 1 ≤ n → m ≠ 0 →
    Real.log (natAbsPrimeFactors_4 a₀ y m) - heightOneSpectrumValuation (n - 1) m - n / r * Real.log |(m : ℝ)| ≤
      ∑ e ∈ Finset.range (r ^ 2 + 1), ((e - (n - 1) : ℕ) : ℝ) * Real.log (primeFactorsFilter_2 r e a₀ y m)

def ArithmeticRothCondition_48 : Prop :=
  ∀ (d K e t₀ k : ℕ) (κ β η s L M lieSubalgebraLieSpan G : ℝ), 0 < K + e → s = 1 / ((K : ℝ) + e) → 0 ≤ η → η ≤ β / 2 →
    η ≤ s / 2 → 0 ≤ L → 0 ≤ M → M ≤ (1 + s) * d → 3 ≤ t₀ → 0 < k → (1 - η) * L ≤ lieSubalgebraLieSpan →
    (M - η - (d - κ) + β / 2) * L ≤ G → (e : ℝ) + 3 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 2) →
    (1 + s) * (K + e) * L - ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k ≤
      K * lieSubalgebraLieSpan + ((t₀ : ℝ) - 2) * G

def PrimeDepCondition_28 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (i i' : ι) (e j : ℕ)
    (hj : j < dep i), j ≤ e →
    ((aevalIdentity p dep (ResidueGeometry.PrimeFieldClosure p) i) ^ e * aevalIdentity p dep (ResidueGeometry.PrimeFieldClosure p) i').coeff j ∈
      Ideal.span {(X (⟨(i, 0), lt_of_le_of_lt (Nat.zero_le j) hj⟩ : elimInr dep) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep) ^
        ((e - j) * p ^ j)}

def PrimeMvPolynomialCondition_34 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n))
    (E lam s M : ℝ) (τ : ArithmeticRothCarrier R → ℝ), 1 ≤ n → 1 ≤ d → F.IsHomogeneous d →
    A ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 E →
    E ≤ k → A ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield_2 p n F) t → 0 ≤ lam → 0 ≤ s → 0 ≤ M →
    M ≤ d * (1 + s) → (∀ l, 0 ≤ τ l) → τ (Sum.inl 0) ≤ (1 + s) * lam → τ (Sum.inl 1) ≤ (1 + s) * lam →
    τ (Sum.inl 2) ≤ M * lam →
    ∃ P ∈ submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k ⊓
        submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) τ
          (lam * ((1 + s) * E - ((t : ℝ) - 1) * ((1 + s) * d - M))) ⊓
        submoduleDep_3 p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (inlInProof_24 R) ((t : ℝ) - 1),
      subfieldInProof_27 p n R A - P ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F) *
        submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k

def PrimeMvPolynomialCondition_31 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R K : ℕ) (F : MvPolynomial (Fin 2) ℤ)
    (B : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n), 1 ≤ n → K ≤ k →
    B ∈ submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 ((k - K : ℕ) : ℝ) →
    grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 1) : MvPolynomial (ArithmeticRothCarrier R) ℤ)) ^ K * B ∈
      (Submodule.span (ResidueGeometry.PrimeFieldClosure p)
          {grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inl 3) : MvPolynomial (ArithmeticRothCarrier R) ℤ)) ^ K} ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F)) * submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k

def PrimeMvPolynomialCondition_28 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n k R : ℕ) (F : MvPolynomial (Fin 2) ℤ) (g : ℕ) (e : Fin R)
    (E : ℝ) (P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier R => n), 1 ≤ n → ((e : ℕ) + 1 : ℝ) * E ≤ k →
    P ∈ submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 E ⊓
      submoduleDep_3 p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) (inlInProof_24 R) ((g : ℝ) + 1) →
    P ∈ (Submodule.span (ResidueGeometry.PrimeFieldClosure p)
          {grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (X (Sum.inr (e, 0)) : MvPolynomial (ArithmeticRothCarrier R) ℤ)) ^
            (((e : ℕ) - (n - 1)) * g)} ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_19 p n R F)) * submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k

def PrimeMvPolynomialCondition_56 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n r H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬ (p : ℤ) ∣ x * y →
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticRothCarrier (r ^ 2 + 1) => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (elimElimInr r F x y))
      (grpOver p (fun _ : ArithmeticRothCarrier (r ^ 2 + 1) => n) (ResidueGeometry.PrimeFieldClosure p) (X (Sum.inl 0) * X (Sum.inl 1)) ^ (2 * H)) ≠ 0

def FactorialConditionCondition_17 : Prop :=
  MvPolynomialLogCondition_3 → PrimeMvPolynomialCondition_44 → PrimeWittVectorCondition_19 → PrimeWittVectorCondition_18 → PrimeFactorialCondition → MvPolynomialIsHomogeneousCondition_32 → PrimeDepCondition_28 → PrimeMvPolynomialCondition_34 → PrimeMvPolynomialCondition_31 →
    PrimeMvPolynomialCondition_28 → PrimeMvPolynomialCondition_56 → ∀ (n d k r K h e t₀ ν : ℕ), 3 ≤ d → 3 ≤ t₀ → 1 ≤ r → FactorialCondition_8 n d k K h e t₀ ν →
      (r ^ 2 + 1) * (K + e) ≤ k → PrimeWittVectorCondition_34 n d e ν → MvPolynomialLogCondition_2 n d k r K h e t₀

def SqrtCondition_18 : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → RangeCondition 2 d κ → Real.sqrt (2 * d) ≤ κ

def RangeConditionFactorialCondition : Prop :=
  RangeCondition_7 → ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, RangeCondition n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ,
      ArithmeticRothCondition_9 n d (factorialInProof_37 n d t) (arithmeticRoth_23 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      FactorialCondition_8 n d (factorialInProof_37 n d t) K h e t₀ ν ∧ 0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * rangeInProof_8 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def SqrtCondition_12 : Prop :=
  ∀ d t : ℕ, 3 ≤ d → ∀ κ : ℝ, Real.sqrt (2 * d) ≤ κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ K h e t₀ : ℕ,
      ArithmeticRothCondition_9 2 d (factorialInProof_37 2 d t) (arithmeticRoth_23 2 d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      MvPolynomialLogCondition_2 2 d (factorialInProof_37 2 d t) (arithmeticRoth_23 2 d t) K h e t₀

def SqrtCondition_15 : Prop := ∀ (d : ℕ) (κ : ℝ), 1 ≤ d → IsRothExponentAdmissible 2 d κ → Real.sqrt (2 * d) ≤ κ

def LamCondition_24 : Prop :=
  ∀ n d t : ℕ, 3 ≤ n → 3 ≤ d → ∀ κ : ℝ, IsRothExponentAdmissible n d κ → 2 * (1 / ((t : ℝ) + 1)) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ),
      ArithmeticRothCondition_9 n d (factorialInProof_37 n d t) (arithmeticRoth_23 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) ∧
      FactorialCondition_8 n d (factorialInProof_37 n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def MinConditionCondition : Prop := MvPolynomialIsHomogeneousCondition_33 → PrimeNatAbsCondition → MinCondition_2 → MinConditionNatAbsCondition → MinConditionLogCondition → ArithmeticRothCondition_48 → MvPolynomialCondition_18

theorem ltOrGeHA (hC : RangeCondition_7) (hP : RangeConditionFactorialCondition) (hP2 : SqrtCondition_12) (hK : SqrtCondition_18)
    (h5 : RangeCondition_9) (hA : FactorialConditionCondition_17) (h1 : MvPolynomialLogCondition_3) (h2 : PrimeMvPolynomialCondition_44) (h4 : PrimeWittVectorCondition_19) (h6Impl : PrimeWittVectorCondition_18)
    (h7 : PrimeFactorialCondition) (h8Impl : MvPolynomialIsHomogeneousCondition_32) (hW : PrimeDepCondition_28) (h9Impl : PrimeMvPolynomialCondition_34) (hY : PrimeMvPolynomialCondition_31) (hE : PrimeMvPolynomialCondition_28)
    (h10Impl : PrimeMvPolynomialCondition_56) : ArithmeticRothCondition_23 := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have aevalCoeff_5 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ arithmeticRoth_23 n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 h6Impl h7 h8Impl hW h9Impl hY hE h10Impl n d _ _ K h e t₀ ν hd ht hr hA' aevalCoeff_5
        (h5 n d e ν hA'.1 he hν hc)⟩
  · exact hP2 d t hd κ hκ hβ

theorem ltOrGeLam (hP : LamCondition_24) (hP2 : SqrtCondition_12) (hK : SqrtCondition_15) (h5 : LamCondition_22)
    (hA : FactorialConditionCondition_17) (h1 : MvPolynomialLogCondition_3) (h2 : PrimeMvPolynomialCondition_44) (h4 : PrimeWittVectorCondition_19) (h6Impl : PrimeWittVectorCondition_18) (h7 : PrimeFactorialCondition)
    (h8Impl : MvPolynomialIsHomogeneousCondition_32) (hW : PrimeDepCondition_28) (h9Impl : PrimeMvPolynomialCondition_34) (hY : PrimeMvPolynomialCondition_31) (hE : PrimeMvPolynomialCondition_28) (h10Impl : PrimeMvPolynomialCondition_56) :
    AdmFactorialCondition_2 SqrtCondition := by
  intro n d t hn hd κ hκ hβ
  rcases hκ with hκ | ⟨rfl, hκ⟩
  · rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · obtain rfl : n = 2 := by omega
      exact hP2 d t hd κ (hK d κ (by omega) hκ) hβ
    · obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn3 hd κ hκ hβ
      have ht := hG.2.1
      have aevalCoeff_5 := hG.2.2.2.2.2.2.2.2.2.1
      have hr : 1 ≤ arithmeticRoth_23 n d t := le_trans (by norm_num) hG.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 h6Impl h7 h8Impl hW h9Impl hY hE h10Impl n d _ _ K h e t₀ ν hd ht hr hA' aevalCoeff_5
        (h5 n d e ν lam hA'.1 he hl hc)⟩
  · exact hP2 d t hd κ hκ hβ

theorem arithmeticRoth_100 (hL : MinConditionCondition) (h1 : MvPolynomialIsHomogeneousCondition_33) (h2 : PrimeNatAbsCondition) (h3 : MinCondition_2) (h4 : MinConditionNatAbsCondition) (h5 : MinConditionLogCondition)
    (h6Impl : ArithmeticRothCondition_48) : MvPolynomialCondition_18 := hL h1 h2 h3 h4 h5 h6Impl

end Arithmetic.Roth
