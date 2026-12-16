import P.NumberFieldAbc.CharPElimination.LenPull
import P.NumberFieldAbc.FixedDegreeInequality.WittVectorHJ

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace PrimeCharPCondition_35
open Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory Arithmetic.WittVectorMethod.IntegerPointTransfer

variable {p : ℕ} [Fact p.Prime]

theorem totalDegreeMembership {ι : Type} {n : ℕ} (hn : 0 < n) (F : MvPolynomial ι (PrimeFieldClosure p)) :
    grpOver p (fun _ : ι => n) (PrimeFieldClosure p) F ∈ submoduleDep p _ (PrimeFieldClosure p) 1 F.totalDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using grpOverMemSubmoduleDep_2 (p := p) (K := PrimeFieldClosure p) m F 1 1 zero_le_one
      (fun _ _ => le_rfl)

theorem coeffEqSub {α : Type} {n : ℕ} (hn : 0 < n) (P : MvPolynomial α (WittVectorSubfieldCarrier p)) :
    (mvPolynomialWittVector p (PrimeFieldClosure p) (aevalIdentity p (fun _ : α => n) (PrimeFieldClosure p)) P).coeff 0 ^ p ^ (n - 1) =
      grpOver p (fun _ : α => n) (PrimeFieldClosure p) (map (wittVector_25 (PrimeFieldClosure p) (n - 1)) P) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := wittVectorEqGrpOver (p := p) (K := PrimeFieldClosure p) m (id : α → α) P
  rw [rename_id, wittVectorEqCoeff_3] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem inrMemEval {α β κ : Type} {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (den : MvPolynomial α (WittVectorSubfieldCarrier p))
    (num : β → MvPolynomial α (WittVectorSubfieldCarrier p)) (ρ : κ → MvPolynomial α (WittVectorSubfieldCarrier p)) :
    grpOver p (fun _ : (α ⊕ β) ⊕ Bool => n) (PrimeFieldClosure p) (X (.inr true)) -
            (1 + grpOver p (fun _ : (α ⊕ β) ⊕ Bool => n) (PrimeFieldClosure p) (X (.inr false)) *
              grpOver p (fun _ : (α ⊕ β) ⊕ Bool => n) (PrimeFieldClosure p)
                (rename (Sum.inl ∘ Sum.inl) (map (wittVector_25 (PrimeFieldClosure p) (n - 1)) den))) ∈
      submoduleInProof_15 p (PrimeFieldClosure p) n k (fun i => eval₂ (WittVector.map C)
          (aevalIdentity p (fun _ : (α ⊕ β) ⊕ Bool => n) (PrimeFieldClosure p))
        (mvPolynomialInProof_88 den num ρ i)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := grpOverMemEval (p := p) (K := PrimeFieldClosure p) m k hk (mvPolynomialInProof_88 den num ρ) (fun _ => id) none
  simp only [mvPolynomialInProof_88, rename_id, map_sub, map_add, map_one, map_mul, map_X, map_rename] at h
  rw [Nat.add_sub_cancel]
  exact h

theorem split {R : Type} [CommRing R] (B S C U w D : R) (E g : ℕ) (h1 : (1 - U) * S = 1 - U ^ g)
    (h2 : 1 - (1 - U ^ g) ^ E = U ^ g * C) :
    B = D ^ E * B * (S ^ E * w ^ E) + ((1 - U) ^ E - (w * D) ^ E) * (S ^ E * B) + U ^ g *
        (C * B) := by
  have hMemFilterIdentity_3 : (1 - U) ^ E * S ^ E = (1 - U ^ g) ^ E := by rw [← mul_pow, h1]
  linear_combination (-B) * hMemFilterIdentity_3 + B * h2

end PrimeCharPCondition_35

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : DataImpl p α β κ)

open Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory Arithmetic.WittVectorMethod.IntegerPointTransfer PrimeCharPCondition_35 in
theorem bMemDataAt {j E K : ℕ} (hj : j % 3 ≠ 1) (hE : E ≤ D.c) (hK : K ≤ 2 * D.c ^ 2)
    {B : MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)} (hB : B ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.c)
    (hBMemSubmoduleDep : B ∈ submoduleDep p _ (PrimeFieldClosure p) D.τ D.c)
    (h : D.mvPolynomialElimInr D.subfieldInProof_12 ^ E * B ∈ (D.dataAt j ⊔ D.submoduleSubfield_9) * submoduleDep p _ (PrimeFieldClosure p) 1 K) :
    B ∈ D.dataAt (j + 1) := by
  classical
  have hc4Impl := D.lenOneLePowLe
  have hTotalDegreeLePow := D.powBoundInProof_287
  have hNBound_5 : D.N + 1 ≤ D.c := by
    have h0 := D.addBound_59
    have h1 : D.N + 1 ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen + D.n * D.N + D.N +
        1 := by omega
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos D.t)).trans h0)
  have hn := D.nStrictBound
  have hk1Impl : 1 ≤ D.k' := by nlinarith
  have hRenameId : (4 : ℝ) ≤ D.c := by exact_mod_cast hc4Impl
  have hPowIdentity_116 : 4 * (D.c : ℝ) ^ 2 ≤ D.k' := by exact_mod_cast hTotalDegreeLePow
  have hAlgebraMapMembership : (E : ℝ) ≤ D.c := by exact_mod_cast hE
  have hMulDistinct_2 : (K : ℝ) ≤ 2 * (D.c : ℝ) ^ 2 := by exact_mod_cast hK
  have realInProof_33 : (D.N : ℝ) + 1 ≤ D.c := by exact_mod_cast hNBound_5
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have inlInr : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  set IsUltrametricDistFderivIdentity := grpOver p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PrimeFieldClosure p) (X (.inr true)) with hUbImpl
  set differentiableOnIdentity := grpOver p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PrimeFieldClosure p) (X (.inr false)) with hab
  set g := D.c + 1 with hg
  set S := ∑ i ∈ Finset.range g, IsUltrametricDistFderivIdentity ^ i with hS
  set C := ∑ i ∈ Finset.range E, (1 - IsUltrametricDistFderivIdentity ^ g) ^ i with hC
  have hDb : D.mvPolynomialElimInr D.subfieldInProof_12 = grpOver p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PrimeFieldClosure p)
      (rename (Sum.inl ∘ Sum.inl) (map (wittVector_25 (PrimeFieldClosure p) (D.n - 1)) D.den)) := by
    rw [mvPolynomialElimInr, subfieldInProof_12, coeffEqSub hn]
    exact (D.primeCharP_2 _ (Sum.inl_injective.comp Sum.inl_injective)).2.2.2.1 _
  have hrel : IsUltrametricDistFderivIdentity - (1 + differentiableOnIdentity * D.mvPolynomialElimInr D.subfieldInProof_12) ∈ D.submoduleSubfield_9 := by
    rw [hDb]
    exact inrMemEval hn hk1Impl D.den D.num D.ρ
  have hX1 : ∀ l, grpOver p (fun _ : (α ⊕ β) ⊕ Bool => D.n) (PrimeFieldClosure p) (X l) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 1 :=
      fun l => by
    simpa using totalDegreeMembership (p := p) hn (X l : MvPolynomial ((α ⊕ β) ⊕ Bool) (PrimeFieldClosure p))
  have hDN : D.mvPolynomialElimInr D.subfieldInProof_12 ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.N := by
    rw [hDb]
    refine depBound_5 ?_ (totalDegreeMembership hn _)
    exact_mod_cast (totalDegree_rename_le _ _).trans ((mvPolynomialLeTotalDegree _ D.den).trans D.hDenLeN)
  have hUg : IsUltrametricDistFderivIdentity ^ g ∈ submoduleDep p _ (PrimeFieldClosure p) 1 g := by
    simpa using powMemDep (hX1 (.inr true)) g
  have hAddIdentity_10 : S ∈ submoduleDep p _ (PrimeFieldClosure p) 1 g := by
    refine Submodule.sum_mem _ fun i hi => depBound_5 ?_ (powMemDep (hX1 (.inr true)) i)
    have : (i : ℝ) ≤ g := by exact_mod_cast (Finset.mem_range.1 hi).le
    linarith
  have hExpSymNonneg : C ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (E * g) := by
    have hY : 1 - IsUltrametricDistFderivIdentity ^ g ∈ submoduleDep p _ (PrimeFieldClosure p) 1 g := sub_mem (depMembership_2 (by positivity)) hUg
    refine Submodule.sum_mem _ fun i hi => depBound_5 ?_ (powMemDep hY i)
    have : (i : ℝ) ≤ E := by exact_mod_cast (Finset.mem_range.1 hi).le
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h1U : 1 - IsUltrametricDistFderivIdentity ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.c :=
    sub_mem (depMembership_2 (by positivity)) (depBound_5 (by linarith) (hX1 _))
  have hDerivativeEqPos : -differentiableOnIdentity * D.mvPolynomialElimInr D.subfieldInProof_12 ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.c :=
    depBound_5 (by linarith) (mulMemDep (neg_mem (hX1 (.inr false))) hDN)
  have hMulBound_24 : ((g : ℕ) : ℝ) = D.c + 1 := by rw [hg]; push_cast; ring
  have e1 : (1 - IsUltrametricDistFderivIdentity) * S = 1 - IsUltrametricDistFderivIdentity ^ g := by
    have := geom_sum_mul IsUltrametricDistFderivIdentity g
    linear_combination (-1 : MatrixCoeffCarrier (PrimeFieldClosure p) D.n ((α ⊕ β) ⊕ Bool)) * this
  have e2 : 1 - (1 - IsUltrametricDistFderivIdentity ^ g) ^ E = IsUltrametricDistFderivIdentity ^ g * C := by
    have := geom_sum_mul (1 - IsUltrametricDistFderivIdentity ^ g) E
    rw [← hC] at this
    linear_combination this
  have hplImpl : D.surjectiveIffValuation j = .inr true := by simp [surjectiveIffValuation, hj]
  have hex : D.eeInProof j = D.c + 1 := by simp [eeInProof, hj]
  have hbdImpl : D.bound j = D.c := by simp [bound, hj]
  unfold dataAt submoduleSubfield_6
  refine Arithmetic.WittVectorMethod.IntegerPointTransfer.xMemArithmetic (depBound_5 ?_ hB) (by rw [hbdImpl]; exact hBMemSubmoduleDep) fun _ => ?_
  · have : (D.c : ℝ) ≤ 4 * (D.c : ℝ) ^ 2 := by nlinarith
    linarith
  show B ∈ (Submodule.span (PrimeFieldClosure p) {grpOver p _ (PrimeFieldClosure p) (X (D.surjectiveIffValuation j)) ^ D.eeInProof j} ⊔ D.submoduleSubfield_9 ⊔
      D.dataAt j) *
    submoduleDep p _ (PrimeFieldClosure p) 1 D.k'
  rw [hplImpl, hex, split B S C IsUltrametricDistFderivIdentity (-differentiableOnIdentity) (D.mvPolynomialElimInr D.subfieldInProof_12) E g e1 e2]
  refine add_mem (add_mem ?_ ?_) ?_
  ·
    have h3 := mulMemDep_2 h (mulMemDep (powMemDep hAddIdentity_10 E) (powMemDep (neg_mem (hX1 (.inr false))) E))
    refine xMemDep (sup_le le_sup_right (le_sup_right.trans le_sup_left)) ?_ h3
    rw [hMulBound_24]
    nlinarith
  ·
    have hxy : (1 - IsUltrametricDistFderivIdentity) - -differentiableOnIdentity * D.mvPolynomialElimInr D.subfieldInProof_12 ∈ D.submoduleSubfield_9 := by
      have := neg_mem hrel
      convert this using 1
      ring
    have h3 := mulMemDep_2 (powMemDep_3 (by positivity) h1U hDerivativeEqPos hxy E)
        (mulMemDep (powMemDep hAddIdentity_10 E) hB)
    refine xMemDep (le_sup_right.trans le_sup_left) ?_ h3
    rw [hMulBound_24]
    nlinarith
  ·
    have hCB := mulMemDep hExpSymNonneg hB
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (depBound_5 ?_ hCB)
    rw [hMulBound_24]
    nlinarith

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition

end

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.WittVectorMethod.RationalPointInProof

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem depMembership_8 : (1 : MatrixCoeffCarrier K n ι) ∈ submoduleDep p (fun _ : ι => n) K 1 0 := by
  simpa using powMemDep (p := p) (zero_mem (submoduleDep p (fun _ : ι => n) K 1 0)) 0

def fractionRing_3 (d : MatrixCoeffCarrier K n ι) (hd : d ≠ 0) (lam : ℝ) : WittVectorDegrees.MulCompatibleAddSubgroups (FractionRing (MatrixCoeffCarrier K n ι)) where
  F x :=
    { carrier := {y | ∃ B ∈ submoduleDep p (fun _ : ι => n) K 1 (lam * x),
        algebraMap _ (FractionRing (MatrixCoeffCarrier K n ι)) d ^ x * y = algebraMap _ _ B}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
        exact ⟨B + B', add_mem hB hB', by rw [mul_add, h, h', map_add]⟩
      neg_mem' := by
        rintro a ⟨B, hB, h⟩
        exact ⟨-B, neg_mem hB, by rw [mul_neg, h, map_neg]⟩ }
  one := ⟨1, by simpa using depMembership_8 (p := p) (K := K) (n := n) (ι := ι), by simp⟩
  mul := by
    rintro x x' a b ⟨B, hB, h⟩ ⟨B', hB', h'⟩
    have hd' : algebraMap _ (FractionRing (MatrixCoeffCarrier K n ι)) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
    refine ⟨B * B', ?_, ?_⟩
    · have := mulMemDep hB hB'
      rw [show lam * ((x + x' : ℤ) : ℝ) = lam * x + lam * x' by push_cast; ring]
      exact this
    · rw [zpow_add₀ hd', map_mul, ← h, ← h']
      ring

theorem monotoneFractionRing (d : MatrixCoeffCarrier K n ι) (hd : d ≠ 0) {lam : ℝ}
    (hdl : d ∈ submoduleDep p (fun _ : ι => n) K 1 lam) : Monotone (fractionRing_3 (p := p) d hd lam).F := by
  intro x x' hxx' y ⟨B, hB, h⟩
  have hd' : algebraMap _ (FractionRing (MatrixCoeffCarrier K n ι)) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hd
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, x' = x + k := ⟨(x' - x).toNat, by omega⟩
  refine ⟨d ^ k * B, ?_, ?_⟩
  · have := mulMemDep (powMemDep hdl k) hB
    rw [show lam * ((x + k : ℤ) : ℝ) = k * lam + lam * x by push_cast; ring]
    exact this
  · rw [zpow_add₀ hd', zpow_natCast, map_mul, map_pow, ← h]
    ring

end Helpers

theorem charPFractionRing (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    WittVectorCoeffCondition p K n := by
  intro ι c Dv hn hD0 hDv E hE j hj
  have : CharP (FractionRing (MatrixCoeffCarrier K n ι)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (MatrixCoeffCarrier K n ι))).injective p
  set d : FractionRing (MatrixCoeffCarrier K n ι) := algebraMap _ _ (Dv.coeff 0) with hSubEqD
  have hd : d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hD0
  set lam : ℝ := c * p / p ^ n with lamInProof_115
  have hcoefImpl : ∀ i < n, Dv.coeff i ∈ submoduleDep p (fun _ : ι => n) K 1 (lam * p ^ i) := fun i hi => by
    have := hDv i hi
    rw [show c * (p : ℝ) ^ (i + 1) / p ^ n = lam * p ^ i by rw [lamInProof_115, pow_succ]; ring] at this
    exact this
  have hc0 : Dv.coeff 0 ∈ submoduleDep p (fun _ : ι => n) K 1 lam := by simpa using hcoefImpl 0 hn
  have hm := monotoneFractionRing (p := p) (Dv.coeff 0) hD0 hc0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set X : WittVector p (FractionRing (MatrixCoeffCarrier K (m + 1) ι)) :=
    WittVector.teichmuller p d⁻¹ * WittVector.map (algebraMap _ _) Dv with logInProof_180
  have hXc : ∀ i, X.coeff i = d⁻¹ ^ p ^ i * algebraMap _ _ (Dv.coeff i) := fun i => by
    rw [logInProof_180, WittVectorDegrees.wittVectorEqCoeff, WittVector.map_coeff]
  have hClosedBallMembership : X.coeff 0 = 1 := by rw [hXc, pow_zero, pow_one, ← hSubEqD, inv_mul_cancel₀ hd]
  have hXR : WittVectorDegrees.CoeffCondition_3 (fractionRing_3 (p := p) (Dv.coeff 0) hD0 lam) 0 m X := by
    intro i hi
    rcases i with _ | k
    · refine ⟨1, by simpa using depMembership_8 (p := p) (K := K) (n := m + 1) (ι := ι), ?_⟩
      rw [hClosedBallMembership]; simp
    · refine ⟨Dv.coeff 0 ^ (k * p ^ (k + 1)) * Dv.coeff (k + 1), ?_, ?_⟩
      · have := mulMemDep (powMemDep hc0 (k * p ^ (k + 1))) (hcoefImpl (k + 1) (by omega))
        rw [show lam * (((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) : ℤ) =
          ((k * p ^ (k + 1) : ℕ) : ℝ) * lam + lam * (p : ℝ) ^ (k + 1) by push_cast; ring]
        exact this
      · rw [show ((0 : ℤ) + ((k + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (k + 1) =
          ((k * p ^ (k + 1) + p ^ (k + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast, hXc,
          ← hSubEqD, map_mul, map_pow, ← hSubEqD, pow_add]
        rw [show d ^ (k * p ^ (k + 1)) * d ^ p ^ (k + 1) * (d⁻¹ ^ p ^ (k + 1) *
            algebraMap _ _ (Dv.coeff (k + 1))) = d ^ (k * p ^ (k + 1)) * (d * d⁻¹) ^ p ^ (k + 1) *
            algebraMap _ _ (Dv.coeff (k + 1)) by ring, mul_inv_cancel₀ hd, one_pow, mul_one]
  have hY := (WittVectorDegrees.CoeffCondition_3.pow hm hXR (p ^ m - 1)).toI hm
  have hEX : E * X = WittVector.teichmuller p d⁻¹ := by
    rw [logInProof_180, mul_comm E, mul_assoc, hE, mul_one]
  have htrImpl : WittVector.truncate (m + 1) E =
      WittVector.truncate (m + 1) (WittVector.teichmuller p d⁻¹ * X ^ (p ^ m - 1)) := by
    have h1 := WittVectorDegrees.wittVectorEqOne (m := m) hClosedBallMembership
    have hp : p ^ m - 1 + 1 = p ^ m :=
      Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)
    calc WittVector.truncate (m + 1) E
        = WittVector.truncate (m + 1) E * WittVector.truncate (m + 1) (X ^ p ^ m) := by
          rw [h1, mul_one]
      _ = WittVector.truncate (m + 1) (E * X ^ p ^ m) := by rw [map_mul]
      _ = _ := by
        have hUnderIdentity : X ^ p ^ m = X * X ^ (p ^ m - 1) := by rw [← pow_succ', hp]
        rw [hUnderIdentity, ← mul_assoc, hEX]
  have hDenEqOne : E.coeff j = d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j := by
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) htrImpl
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVectorDegrees.wittVectorEqCoeff] at this
    exact this
  obtain ⟨B, hB, hBeq⟩ := hY j (by omega)
  refine ⟨B, ?_, ?_⟩
  · refine depIffSupport.2 fun a ha => (depIffSupport.1 hB a ha).trans ?_
    rw [lamInProof_115]
    push_cast
    have hpj : (0 : ℝ) ≤ c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) := by positivity
    have : c * (p : ℝ) / p ^ (m + 1) * (((0 : ℝ) + m) * (p : ℝ) ^ j) =
        m * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) := by rw [pow_succ (p : ℝ) j]; ring
    rw [this, show ((m : ℝ) + 1) * c * (p : ℝ) ^ (j + 1) / p ^ (m + 1) =
      ((m : ℝ) + 1) * (c * (p : ℝ) ^ (j + 1) / p ^ (m + 1)) by ring]
    nlinarith
  · rw [hDenEqOne, ← hBeq, map_pow, ← hSubEqD,
      show ((0 : ℤ) + (m : ℤ)) * (p : ℤ) ^ j = ((m * p ^ j : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast,
      show (m + 1) * p ^ j = m * p ^ j + p ^ j by ring, pow_add]
    rw [show d ^ (m * p ^ j) * d ^ p ^ j * (d⁻¹ ^ p ^ j * (X ^ (p ^ m - 1)).coeff j) =
      d ^ (m * p ^ j) * (d * d⁻¹) ^ p ^ j * (X ^ (p ^ m - 1)).coeff j by ring, mul_inv_cancel₀ hd,
      one_pow, mul_one]

end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition

end
