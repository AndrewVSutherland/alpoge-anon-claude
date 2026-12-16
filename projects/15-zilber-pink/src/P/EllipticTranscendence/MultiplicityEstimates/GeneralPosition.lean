import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.PeriodPairIsElliptic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.Z

open IsogenyEstimates.TranscendenceMethod

noncomputable section

def PeriodPairLatticeCondition_10 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def PeriodPairLatticeCondition_26 : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice → a + b ∉ L.lattice →
    PeriodPair.weierstrassP L a ≠ PeriodPair.weierstrassP L b →
      PeriodPair.weierstrassP L (a + b) =
        ((PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) /
            (PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b)) ^ 2 / 4 -
          PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b

def PeriodPairLatticeCondition_16 : Prop :=
  ∀ (L : PeriodPair) (x y : ℂ), y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃ →
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x ∧ PeriodPair.derivWeierstrassP L z = y

section periodPair_42

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

def idealAddSubmonoid_2 : Ideal addSubmonoidInProof :=
  Ideal.span (Set.range fun i : Fin 4 => eisensteinSeriesUpperHalfPlane i ^ 2 - Polynomial.aeval (nodeInProof i) (Λ.traceEqZero i))

def idealAddSubmonoid (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) : Ideal addSubmonoidInProof :=
  idealAddSubmonoid_2 Λ ⊔ Ideal.span {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n ∧ b = Λ.addSubmonoidInProof_2 κ (mvPolynomialAddSubmonoid F)}

def LatticeCondition_5 (z : Fin 4 → ℂ) : Prop := ∀ i, z i ∉ (Λ.detEqFromCols i).lattice

def ZsImpl (p : Ideal addSubmonoidInProof) : Set (Fin 4 → ℂ) :=
  {z | LatticeCondition_5 Λ z ∧ ∀ b ∈ p, MvPolynomial.aeval (Λ.maxLeRange z) b = 0}

theorem matrixNegRight (v w : Fin 4 → ℂ) : Λ.natDegreeBound (v + w) = Λ.natDegreeBound v + Λ.natDegreeBound w := by
  simp [PeriodPairMatrixPrimData.natDegreeBound, add_smul, Finset.sum_add_distrib]

theorem smulSumSmulSmulEq (c : ℂ) (v : Fin 4 → ℂ) : Λ.natDegreeBound (c • v) = c • Λ.natDegreeBound v := by
  simp [PeriodPairMatrixPrimData.natDegreeBound, Finset.smul_sum, smul_smul]

theorem valueEqZero_133 : Λ.natDegreeBound 0 = 0 := by
  simp [PeriodPairMatrixPrimData.natDegreeBound]

def Stab (p : Ideal addSubmonoidInProof) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ b ∈ p, Λ.natDegreeBound v b ∈ p}
  add_mem' := by
    intro v w hvImpl hw b hb
    show Λ.natDegreeBound (v + w) b ∈ p
    rw [matrixNegRight, Derivation.add_apply]
    exact p.add_mem (hvImpl b hb) (hw b hb)
  zero_mem' := by
    intro b _
    rw [valueEqZero_133]
    simp
  smul_mem' := by
    intro c v hvImpl b hb
    show Λ.natDegreeBound (c • v) b ∈ p
    rw [smulSumSmulSmulEq, Derivation.smul_apply]
    exact Submodule.smul_of_tower_mem p c (hvImpl b hb)

end periodPair_42

def subringMvPowerSeries_2 (J : Finset (Fin 4)) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ i, i ∉ J → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c v hvImpl i hi
    simp [hvImpl i hi]

def proj {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (subringMvPowerSeries_2 J) V) :
    (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  (subringMvPowerSeries_2 J).subtype ∘ₗ Submodule.projectionOnto (subringMvPowerSeries_2 J) V h

section periodPair_48

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

def sig {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (subringMvPowerSeries_2 J) V) : ℕ :=
  Module.finrank ℂ (Λ.subgroupAdicCompletion.map (proj h))

def addSubgroupInProof_27 (J : Finset (Fin 4)) : AddSubgroup (Fin 4 → ℂ) :=
  Λ.submoduleRatFunc ⊓ (subringMvPowerSeries_2 J).toAddSubgroup

end periodPair_48

def finRangeFoldr {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (μ : Fin n →₀ ℕ) : B → B :=
  (List.finRange n).foldr (fun j g => (⇑(δ j))^[μ j] ∘ g) id

def mvPowerSeries_17 {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : MvPowerSeries (Fin n) ℂ :=
  fun μ => (∏ j, ((μ j).factorial : ℂ))⁻¹ * α (finRangeFoldr δ μ b)

def idealMvPowerSeries_4 (n : ℕ) : Ideal (MvPowerSeries (Fin n) ℂ) :=
  RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := ℂ))

def wt (σ T' : ℕ) {n : ℕ} : Fin n → ℕ := fun j => if (j : ℕ) < σ then 1 else T'

section periodPair_47

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

def addSubmonoidMvPowerSeries {n : ℕ} (u : Fin n → Fin 4 → ℂ) (w : Fin 4 → ℂ) : addSubmonoidInProof → MvPowerSeries (Fin n) ℂ :=
  mvPowerSeries_17 (fun j => Λ.natDegreeBound (u j)) (MvPolynomial.aeval (Λ.maxLeRange w)).toRingHom

def GeneralPositionImpl (p : Ideal addSubmonoidInProof) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Prop :=
  p1 ∈ subringMvPowerSeries_2 J ∧ ∀ i ∈ J, (∀ γ ∈ Γ, 2 * (p1 i + γ i) ∉ (Λ.detEqFromCols i).lattice) ∧
    ∀ c : ℂ, nodeInProof i - MvPolynomial.C c ∈ p →
      2 * p1 i ∉ (Λ.detEqFromCols i).lattice ∧ Λ.inlEqValueNonpos i (p1 i) ≠ c ∧ Λ.inlEqValueNonpos i (2 * p1 i) ≠ c

def IntegralIdentityLogCondition (p : Ideal addSubmonoidInProof) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 z : Fin 4 → ℂ) :
    Prop :=
  z ∈ ZsImpl Λ p ∧ LatticeCondition_5 Λ (z - p1) ∧
    ∀ γ ∈ Γ, LatticeCondition_5 Λ (z + γ) ∧ ∀ i ∈ J, Λ.inlEqValueNonpos i (p1 i + γ i) ≠ Λ.inlEqValueNonpos i (z i - p1 i)

def idealMvPowerSeries_9 (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) (p : Ideal addSubmonoidInProof) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ)
    (γ : Fin 4 → ℂ) : Ideal (MvPowerSeries (Fin m) ℂ) :=
  Ideal.span {f | ∃ (z : Fin 4 → ℂ) (b : addSubmonoidInProof), IntegralIdentityLogCondition Λ p J Γ p1 z ∧ b ∈ idealAddSubmonoid Λ F n ∧
    f = addSubmonoidMvPowerSeries Λ u (z + γ) b}

end periodPair_47

abbrev MvPolynomialCarrier_6 : Type := MvPolynomial (Fin 8 ⊕ Fin 8) ℂ

def mvPolynomialInl (i : Fin 4) : MvPolynomialCarrier_6 := MvPolynomial.X (Sum.inl (Fin.castAdd 4 i))
def mvPolynomialInl_2 (i : Fin 4) : MvPolynomialCarrier_6 := MvPolynomial.X (Sum.inl (Fin.natAdd 4 i))
def mvPolynomialInr (i : Fin 4) : MvPolynomialCarrier_6 := MvPolynomial.X (Sum.inr (Fin.castAdd 4 i))
def rangeInclusionDep (i : Fin 4) : MvPolynomialCarrier_6 := MvPolynomial.X (Sum.inr (Fin.natAdd 4 i))

def castAddNatAdd (J : Finset (Fin 4)) : Set (Fin 8) :=
  {k | ∃ i ∈ J, k = Fin.castAdd 4 i ∨ k = Fin.natAdd 4 i}

def mvPolynomialArrIdentity (l : ℂ) (i : Fin 4) : MvPolynomialCarrier_6 :=
  (mvPolynomialInl_2 i - rangeInclusionDep i) ^ 2 - (MvPolynomial.C (arrIdentity l) + mvPolynomialInl i + mvPolynomialInr i) * (mvPolynomialInl i - mvPolynomialInr i) ^ 2

def spec (a : Fin 8 → ℂ) : MvPolynomialCarrier_6 →ₐ[ℂ] addSubmonoidInProof :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X fun k => MvPolynomial.C (a k))

section periodPair_46

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

def derivationInProof_38 (i : Fin 4) : Derivation ℂ MvPolynomialCarrier_6 MvPolynomialCarrier_6 :=
  (2 * rangeInclusionDep i) • MvPolynomial.pderiv (Sum.inr (Fin.castAdd 4 i)) +
    (Polynomial.aeval (mvPolynomialInr i) (Polynomial.derivative (Λ.traceEqZero i))) •
      MvPolynomial.pderiv (Sum.inr (Fin.natAdd 4 i))

def derivationInProof_36 (v : Fin 4 → ℂ) : Derivation ℂ MvPolynomialCarrier_6 MvPolynomialCarrier_6 := ∑ i, v i • derivationInProof_38 Λ i

def derivationInProof_34 (κ : Fin 2 → ℕ) : MvPolynomialCarrier_6 → MvPolynomialCarrier_6 :=
  (⇑(derivationInProof_36 Λ Λ.w1Impl))^[κ 0] ∘ (⇑(derivationInProof_36 Λ Λ.w2Impl))^[κ 1]

def PowBoundAddBoundLamSqLeData (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ) : MvPolynomialCarrier_6 :=
  ∑ m ∈ F.support, MvPolynomial.C (F.coeff m) *
    ∏ i : Fin 4, if i ∈ J then (mvPolynomialInl i - mvPolynomialInr i) ^ (2 * D - 2 * m i) * mvPolynomialArrIdentity l i ^ m i
      else mvPolynomialInr i ^ m i

def addSubmonoidInProof_8 (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal addSubmonoidInProof) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Set addSubmonoidInProof :=
  {b | ∃ (κ : Fin 2 → ℕ) (z : Fin 4 → ℂ), κ 0 + κ 1 ≤ n ∧ IntegralIdentityLogCondition Λ p J Γ p1 z ∧
    b = spec (Λ.maxLeRange (z - p1)) (derivationInProof_34 Λ κ (PowBoundAddBoundLamSqLeData l J D F))}

end periodPair_46

def AlgBallCondition : Prop :=
  ∀ (I : ℕ → Ideal addSubmonoidInProof) (q : Ideal addSubmonoidInProof), q.IsPrime → (∀ r < 9, I r ≤ I (r + 1)) → I 9 ≤ q →
    ∃ r < 9, ∃ p : Ideal addSubmonoidInProof, p.IsPrime ∧ I (r + 1) ≤ p ∧ p ≤ q ∧
      ∃ e : addSubmonoidInProof, e ∉ p ∧ ∃ c : ℕ, Ideal.span {e} * p ^ c ≤ I r

def AlgDerivCondition : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (z : Fin 4 → ℂ), LatticeCondition_5 Λ z →
    ∀ b ∈ idealAddSubmonoid_2 Λ, MvPolynomial.aeval (Λ.maxLeRange z) b = 0

def AddSubmonoidLatticeCondition : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (z v : Fin 4 → ℂ) (t : ℂ) (b : addSubmonoidInProof), LatticeCondition_5 Λ (z + t • v) →
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.maxLeRange (z + s • v)) b)
      (MvPolynomial.aeval (Λ.maxLeRange (z + t • v)) (Λ.natDegreeBound v b)) t

def IdealAddSubmonoidCondition_2 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (p : Ideal addSubmonoidInProof) (z v : Fin 4 → ℂ), z ∈ ZsImpl Λ p → v ∈ Stab Λ p →
    LatticeCondition_5 Λ (z + v) → z + v ∈ ZsImpl Λ p

def IdealAddSubmonoidCondition_4 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (p : Ideal addSubmonoidInProof) (F : MvPolynomial (Fin 4) ℂ), F ≠ 0 → mvPolynomialAddSubmonoid F ∈ p →
    (ZsImpl Λ p).Nonempty → Stab Λ p ≠ ⊤

def SeparableCondition_4 : Prop :=
  PeriodPairLatticeCondition_10 → ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (i : Fin 4), (Λ.traceEqZero i).Separable

def IdealAddSubmonoidCondition_3 : Prop :=
  PeriodPairLatticeCondition_10 → ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (p : Ideal addSubmonoidInProof), p.IsPrime → idealAddSubmonoid_2 Λ ≤ p →
    ∀ (i : Fin 4) (c : ℂ), nodeInProof i - MvPolynomial.C c ∈ p → ∀ v ∈ Stab Λ p, v i = 0

def DerivationMvPowerSeriesCondition : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] (n : ℕ) (δ : Fin n → Derivation ℂ B B),
    (∀ i j b, δ i (δ j b) = δ j (δ i b)) → ∀ α : B →+* ℂ,
      ∃ Φ : B →+* MvPowerSeries (Fin n) ℂ, ∀ b, Φ b = mvPowerSeries_17 δ α b

def MvPolynomialIdealCondition_10 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal addSubmonoidInProof)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ), (∀ i, F.degreeOf i < D) →
      ∀ b ∈ addSubmonoidInProof_8 Λ F D n p J Γ p1,
        b ∈ MvPolynomial.supported ℂ (castAddNatAdd J) ∧ b.totalDegree ≤ 12 * D

def MvPolynomialIdealCondition_11 : Prop :=
  PeriodPairLatticeCondition_26 → ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal addSubmonoidInProof)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ), (∀ i, F.degreeOf i < D) → (∀ j, u j ∈ subringMvPowerSeries_2 J) →
      (∀ γ ∈ Γ, γ ∈ subringMvPowerSeries_2 J) → GeneralPositionImpl Λ p J Γ p1 →
        ∀ γ ∈ Γ, Ideal.span (addSubmonoidMvPowerSeries Λ u (p1 + γ) '' addSubmonoidInProof_8 Λ F D n p J Γ p1) =
          idealMvPowerSeries_9 Λ F n p J Γ p1 u γ

def IdealAddSubmonoidCondition_5 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (p : Ideal addSubmonoidInProof), p.IsPrime →
    ∀ (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)), ∃ p1 : Fin 4 → ℂ, GeneralPositionImpl Λ p J Γ p1

def MvPolynomialIdealCondition_8 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (F : MvPolynomial (Fin 4) ℂ) (T' r : ℕ) (p : Ideal addSubmonoidInProof)
    (J : Finset (Fin 4)) (h : IsCompl (subringMvPowerSeries_2 J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    idealAddSubmonoid Λ F ((r + 1) * T') ≤ p → (∀ j : Fin m, (j : ℕ) < sig Λ h → u j ∈ Λ.subgroupAdicCompletion.map (proj h)) →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.submoduleRatFunc, proj h la = γ) →
      ∀ γ ∈ Γ, ∀ f ∈ idealMvPowerSeries_9 Λ F (r * T') p J Γ p1 u γ,
        (T' : ℕ∞) ≤ f.weightedOrder (wt (sig Λ h) T')

def MvPolynomialIdealCondition_9 : Prop :=
  PeriodPairLatticeCondition_16 → PeriodPairLatticeCondition_10 → ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (F : MvPolynomial (Fin 4) ℂ) (n c : ℕ) (p : Ideal addSubmonoidInProof)
    (e : addSubmonoidInProof) (J : Finset (Fin 4)) (h : IsCompl (subringMvPowerSeries_2 J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    p.IsPrime → idealAddSubmonoid_2 Λ ≤ p → idealAddSubmonoid Λ F n ≤ p → e ∉ p → Ideal.span {e} * p ^ c ≤ idealAddSubmonoid Λ F n →
    (ZsImpl Λ p).Nonempty → m = J.card → (∀ j, u j ∈ subringMvPowerSeries_2 J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.submoduleRatFunc, proj h la = γ) → GeneralPositionImpl Λ p J Γ p1 →
      ∀ γ ∈ Γ, ∀ k : ℕ, idealMvPowerSeries_4 m ^ (4 * c) ≤ idealMvPowerSeries_9 Λ F n p J Γ p1 u γ ⊔ idealMvPowerSeries_4 m ^ k

def ContainsSpecialLinearCardCondition_8 : Prop :=
  PeriodPairLatticeCondition_10 → ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (D T' c σ : ℕ) (J : Finset (Fin 4)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) (L : Set addSubmonoidInProof),
    1 ≤ T' → m = J.card → σ ≤ m → (∀ j, u j ∈ subringMvPowerSeries_2 J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, γ ∈ subringMvPowerSeries_2 J) → (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ addSubgroupInProof_27 Λ J → γ = γ') →
    p1 ∈ subringMvPowerSeries_2 J → (∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.detEqFromCols i).lattice) →
    (∀ b ∈ L, b ∈ MvPolynomial.supported ℂ (castAddNatAdd J) ∧ b.totalDegree ≤ 12 * D) →
    (∀ γ ∈ Γ, (∀ f ∈ Ideal.span (addSubmonoidMvPowerSeries Λ u (p1 + γ) '' L),
        (T' : ℕ∞) ≤ f.weightedOrder (wt σ T')) ∧
      ∀ k : ℕ, idealMvPowerSeries_4 m ^ (4 * c) ≤ Ideal.span (addSubmonoidMvPowerSeries Λ u (p1 + γ) '' L) ⊔ idealMvPowerSeries_4 m ^ k) →
      Γ.card * T' ^ σ ≤ (144 * D) ^ m

def ContainsSpecialLinearCardCondition_11 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairMatrixPrimData l) (D : ℕ) (V : Submodule ℂ (Fin 4 → ℂ)), V ≠ ⊤ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k) →
    (∀ (J : Finset (Fin 4)) (h : IsCompl (subringMvPowerSeries_2 J) V) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.submoduleRatFunc, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ addSubgroupInProof_27 Λ J → γ = γ') →
        Γ.card * ((144 * D) ^ 2 + 1) ^ sig Λ h ≤ (144 * D) ^ J.card) →
      Λ.N ≤ (144 * D) ^ 6


theorem latticeConditionGt {l : ℂ} (Λ : PeriodPairMatrixPrimData l) : LatticeCondition_5 Λ (fun i => Λ.periodPair_14 i / 2) := by
  intro i
  fin_cases i <;>
    simp [PeriodPairMatrixPrimData.periodPair_14, PeriodPairMatrixPrimData.detEqFromCols, PeriodPair.ω₁_div_two_notMem_lattice,
      PeriodPair.ω₂_div_two_notMem_lattice]

theorem supLeSupLeftIdealLe {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (F : MvPolynomial (Fin 4) ℂ) {n n' : ℕ} (hn : n ≤ n') :
    idealAddSubmonoid Λ F n ≤ idealAddSubmonoid Λ F n' := by
  refine sup_le_sup_left (Ideal.span_mono ?_) _
  rintro b ⟨κ, hκ, rfl⟩
  exact ⟨κ, hκ.trans hn, rfl⟩

def PeriodPairCondition_2 : Prop :=
  AlgBallCondition → AlgDerivCondition → IdealAddSubmonoidCondition_4 → MvPolynomialIdealCondition_10 → MvPolynomialIdealCondition_11 → IdealAddSubmonoidCondition_5 → MvPolynomialIdealCondition_8 → MvPolynomialIdealCondition_9 → ContainsSpecialLinearCardCondition_8 → ContainsSpecialLinearCardCondition_11 → PeriodPairLatticeCondition_10 → PeriodPairLatticeCondition_26 → PeriodPairLatticeCondition_16 → ValuationConditionDifferentiableOn

end

end IsogenyEstimates.TranscendenceMethod.Z
