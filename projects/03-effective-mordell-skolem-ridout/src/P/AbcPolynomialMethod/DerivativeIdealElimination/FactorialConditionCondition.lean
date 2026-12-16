module
public import P.AbcPolynomialMethod.BinaryFormValueBounds.LogCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

abbrev arithmeticRoth_2 (n : ℕ) : Fin 2 → ℕ := fun _ => n

def wittVectorSubfield (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (ResidueGeometry.PrimeFieldClosure p)) :
    WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) :=
  WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n))) α * aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 0 +
    WittVector.map (algebraMap (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n))) β * aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1

def wittVectorSubfield_2 (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) : WittVector p (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) :=
  aeval (aevalIdentity p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) F

def idealDep_2 {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (dep : ι → ℕ) (n : ℕ)
    (f : WittVector p (idealMvPowerSeries K dep)) (t : ℝ) : Ideal (idealMvPowerSeries K dep) :=
  Ideal.span ((submoduleDep_3 p (fun _ : Unit => n) K 1 t).map (ev K (fun _ : Unit => n) (fun _ => f)).toLinearMap : Set (idealMvPowerSeries K dep))

def subfieldInProof_59 (p : ℕ) [Fact p.Prime] (n : ℕ) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) →ₐ[ResidueGeometry.PrimeFieldClosure p] idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin 3 => n) :=
  rename fun v => (⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩ : elimInr (fun _ : Fin 3 => n))

def subfieldInProof_73 (p : ℕ) [Fact p.Prime] (n : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    Pt p Unit (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin 3 => n) :=
  fun j => aeval (aevalIdentity p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p)) (mvPolynomialInProof_116 F j)

def MvPolynomialLogCondition_3 : Prop :=
  ∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → IsHomogeneousSquarefreeCondition d F → optionEquivLeftEqAeval_2 F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ intLogHeight D ≤ (2 * d) ^ 3 * (1 + Real.log (IsOpenIsConnectedCondition F)) ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ D →
      ¬ (p : ℤ) ∣ optionEquivLeftEqAeval_2 F 1 0 ∧ Squarefree (MvPolynomial.map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) F)

def PrimeMvPolynomialCondition_44 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d : ℕ) (F : MvPolynomial (Fin 2) ℤ), 1 ≤ d → F.IsHomogeneous d →
    ¬ (p : ℤ) ∣ optionEquivLeftEqAeval_2 F 1 0 → Squarefree (MvPolynomial.map (Int.castRingHom (ResidueGeometry.PrimeFieldClosure p)) F) →
    ∃ α β : Fin d → WittVector p (ResidueGeometry.PrimeFieldClosure p), (∀ j < n, (wittVectorSubfield_2 p n F).coeff j = (∏ i, wittVectorSubfield p n (α i) (β i)).coeff j) ∧
      (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) ∧ ∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0

def PrimeWittVectorCondition_34 (n d e ν : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (α β : Fin d → WittVector p (ResidueGeometry.PrimeFieldClosure p)),
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) →
    ∃ Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n), Q ≠ 0 ∧ Q ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 e ∧
      ∀ i, Q ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n (α i) (β i)) ν

def RangeCondition_9 : Prop :=
  ∀ n d e ν : ℕ, 1 ≤ n → 0 < e → 2 * (ν + 2) ≤ e + 4 →
    (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * rangeInProof_8 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1 → PrimeWittVectorCondition_34 n d e ν

def LamCondition_22 : Prop :=
  ∀ (n d e ν : ℕ) (lam : ℝ), 1 ≤ n → 0 < e → 0 ≤ lam →
    (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n) → PrimeWittVectorCondition_34 n d e ν

def PrimeWittVectorCondition_19 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d t : ℕ) (α β : Fin d → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)) (E : ℝ), 1 ≤ n → 1 ≤ d →
    (∀ i, (α i).coeff 0 ≠ 0 ∨ (β i).coeff 0 ≠ 0) → (∀ i j, i ≠ j → (α i * β j - α j * β i).coeff 0 ≠ 0) →
    Q ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 E →
    (∀ i, Q ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n (α i) (β i)) t) →
    grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ ((d - 1) * (n + 2) * (t + 1)) * Q ∈
      idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (∏ i, wittVectorSubfield p n (α i) (β i)) t

def PrimeWittVectorCondition_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (α β : WittVector p (ResidueGeometry.PrimeFieldClosure p)) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n))
    (ν c : ℝ) (I : ProjectiveVarietiesCondition (arithmeticRoth_2 n)), Q ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n α β) ν → asIdealEqP p 1 I ≤ c →
    D p (ResidueGeometry.PrimeFieldClosure p) I Q ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield p n α β) (ν - c)

def PrimeFactorialCondition : Prop :=
  ∀ (S N₁ : ℕ) (p : ℕ) [Fact p.Prime], factorialInProof_5 S N₁ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : idealMvPowerSeries K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ submoduleDep_2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ factorialInProof_5 S N₁ ∧
        grpOver p dep K h ∈ idealDep p (2 * S) Q

def MvPolynomialIsHomogeneousCondition_32 : Prop :=
  ∀ (K : Type) [Field K] (h : MvPolynomial (Fin 2) K) (δ H : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ H →
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 1 ^ (3 * H)) ∧
    (∃ a b : MvPolynomial (Fin 2) K, a.totalDegree ≤ 4 * H ∧ b.totalDegree ≤ 4 * H ∧
      (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * h) + b * X 0 ^ (3 * H))

def PrimeMvPolynomialCondition_60 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n d k t : ℕ) (F : MvPolynomial (Fin 2) ℤ) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n))
    (E κ lam s : ℝ) (τ : Fin 3 → ℝ), 1 ≤ n → F.IsHomogeneous d → A ∈ submoduleDep_2 p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) 1 E →
    E ≤ k → A ∈ idealDep_2 p (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n) n (wittVectorSubfield_2 p n F) t → 0 ≤ κ → 0 ≤ lam → 0 ≤ s →
    0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    ∃ P ∈ submoduleDep p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 1 k ⊓
        submoduleDep p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) τ (lam * ((1 + s) * E - κ * ((t : ℝ) - 1))),
      subfieldInProof_59 p n A - P ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k (subfieldInProof_73 p n F) * submoduleDep p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) 1 E

def PrimeMvPolynomialCondition_64 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n H : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ), 1 ≤ n → ¬ (p : ℤ) ∣ x * y →
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin 3 => n) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (matrixInProof_65 F x y))
      (grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (X 0 * X 1) ^ (2 * H)) ≠ 0

def RangeCondition_7 : Prop :=
  ∀ (n : ℕ) (c s : ℝ), 1 ≤ n → 0 ≤ c → c ≤ 1 → 0 ≤ s → s ≤ 1 / 2 → rangeInProof_8 n (c * s) ≤ c * rangeInProof_8 n s

def FactorialCondition_8 (n d k K h e t₀ ν : ℕ) : Prop :=
  1 ≤ n ∧ t₀ + 4 * (n - 1) ≤ ν ∧ (d - 1) * (n + 2) * (t₀ + 1) ≤ K ∧ factorialInProof_5 (2 * (n - 1)) e + K + 4 * n ≤ h ∧
    5 * h + e ≤ k ∧ (2 * d) ^ 3 ≤ k

def RangeConditionFactorialCondition_2 : Prop :=
  RangeCondition_7 → ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, RangeCondition n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ ν : ℕ, ArithmeticRothCondition_8 n d (factorialInProof_27 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧ FactorialCondition_8 n d (factorialInProof_27 n d t) K h e t₀ ν ∧
      0 < e ∧ 2 * (ν + 2) ≤ e + 4 ∧
      (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * rangeInProof_8 n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1

def LamFactorialCondition : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, IsRothExponentAdmissible n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ (K h e t₀ ν : ℕ) (lam : ℝ), ArithmeticRothCondition_8 n d (factorialInProof_27 n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      FactorialCondition_8 n d (factorialInProof_27 n d t) K h e t₀ ν ∧ 0 < e ∧ 0 ≤ lam ∧
      (d : ℝ) * ((e : ℝ) + lam * ν + 2 * (2 + lam)) ^ (2 * n) < (1 + lam) ^ n * (e : ℝ) ^ (2 * n)

def FactorialConditionCondition_13 : Prop :=
  MvPolynomialLogCondition_3 → PrimeMvPolynomialCondition_44 → PrimeWittVectorCondition_19 → PrimeWittVectorCondition_18 → PrimeFactorialCondition → MvPolynomialIsHomogeneousCondition_32 → PrimeMvPolynomialCondition_60 → PrimeMvPolynomialCondition_64 →
    ∀ (n d k K h e t₀ ν : ℕ) (κ : ℝ), 3 ≤ d → 0 ≤ κ → FactorialCondition_8 n d k K h e t₀ ν → PrimeWittVectorCondition_34 n d e ν →
      MvPolynomialLogCondition n d k K h e t₀ κ

theorem hAInProof_2 (hC : RangeCondition_7) (hP : RangeConditionFactorialCondition_2) (h5 : RangeCondition_9) (hA : FactorialConditionCondition_13) (h1 : MvPolynomialLogCondition_3)
    (h2 : PrimeMvPolynomialCondition_44) (h4 : PrimeWittVectorCondition_19) (h6Impl : PrimeWittVectorCondition_18) (h7 : PrimeFactorialCondition) (h8Impl : MvPolynomialIsHomogeneousCondition_32) (h9Impl : PrimeMvPolynomialCondition_60)
    (h10Impl : PrimeMvPolynomialCondition_64) : RangeConditionCondition := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, hG, hA', he, hν, hc⟩ := hP hC n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 h6Impl h7 h8Impl h9Impl h10Impl n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν hA'.1 he hν hc)⟩

theorem lamHA (hP : LamFactorialCondition) (h5 : LamCondition_22) (hA : FactorialConditionCondition_13) (h1 : MvPolynomialLogCondition_3) (h2 : PrimeMvPolynomialCondition_44)
    (h4 : PrimeWittVectorCondition_19) (h6Impl : PrimeWittVectorCondition_18) (h7 : PrimeFactorialCondition) (h8Impl : MvPolynomialIsHomogeneousCondition_32) (h9Impl : PrimeMvPolynomialCondition_60) (h10Impl : PrimeMvPolynomialCondition_64) :
    AdmFactorialCondition IsRothExponentAdmissible := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨K, h, e, t₀, ν, lam, hG, hA', he, hl, hc⟩ := hP n d t hn hd κ hκ hβ
  exact ⟨K, h, e, t₀, hG, hA h1 h2 h4 h6Impl h7 h8Impl h9Impl h10Impl n d _ K h e t₀ ν _ hd hG.2.2.2.2.2.2.2.2.1 hA'
    (h5 n d e ν lam hA'.1 he hl hc)⟩

end Arithmetic.Roth
