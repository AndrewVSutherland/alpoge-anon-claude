import P.NumberFieldAbc.CharPElimination.LenPull
import P.NumberFieldAbc.CharPElimination.Split
import P.NumberFieldAbc.CharPElimination.MonicEqZero

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace CardPrimeCondition_3
open Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory

variable {p : ℕ} [Fact p.Prime]

theorem depMembership_4 {ι : Type} {n : ℕ} (hn : 0 < n) (l : ι) :
    grpOver p (fun _ : ι => n) (PrimeFieldClosure p) (X l) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simpa using grpOverMemSubmoduleDep_2 (p := p) (K := PrimeFieldClosure p) m
      (X l : MvPolynomial ι (PrimeFieldClosure p)) 1 1 zero_le_one
    fun _ _ => le_rfl

theorem denMembership {α : Type} {n N : ℕ} (hn : 0 < n) (den : MvPolynomial α (WittVectorSubfieldCarrier p))
    (hN : den.totalDegree ≤ N) :
    (mvPolynomialWittVector p (PrimeFieldClosure p) (aevalIdentity p (fun _ : α => n) (PrimeFieldClosure p)) den).coeff 0 ^ p ^ (n - 1) ∈
      submoduleDep p (fun _ : α => n) (PrimeFieldClosure p) 1 N := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := wittVectorEqGrpOver (p := p) (K := PrimeFieldClosure p) m (id : α → α) den
  rw [rename_id, wittVectorEqCoeff_3] at h
  rw [Nat.add_sub_cancel, mvPolynomialWittVector, MvPolynomial.algebraMap_eq, coe_eval₂Hom]
  simp only [id_eq, AlgHom.id_apply] at h
  rw [h]
  refine Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep
      (grpOverMemSubmoduleDep_2 (p := p) (K := PrimeFieldClosure p) m
    (map (wittVector_25 (PrimeFieldClosure p) m) den) 1 1 zero_le_one fun _ _ => le_rfl) ?_
  rw [one_mul]
  exact_mod_cast (mvPolynomialLeTotalDegree _ den).trans hN

theorem aMemMul {ι : Type} {n : ℕ} {ω : ι → ℝ} {t₀ c : ℝ} {A : MatrixCoeffCarrier (PrimeFieldClosure p) n ι} (h₀ : 0 ≤ t₀)
    (hω : ∀ l, ω l ≤ t₀) (h : A ∈ submoduleDep p _ (PrimeFieldClosure p) 1 c) : A ∈ submoduleDep p _ (PrimeFieldClosure p) ω (t₀ * c) := by
  refine depIffSupport.2 fun a ha => (supportIdentitySumLeSumLe hω a).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (depIffSupport.1 h a ha) h₀)
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

end CardPrimeCondition_3

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : DataImpl p α β κ)

open Arithmetic.WittVectorMethod.IntegerPointTransfer (xMemDep xMemDep_2 depMembership_2)
open Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory (qMemDep prodMemSubmoduleDep)

private theorem prodMemMul_2 {w : ℝ} : ∀ {L : ℕ} (x : Fin L → MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β)),
    (∀ i, D.subfieldInProof_22 (x i) ∈ D.isUnitGtElim w) → D.subfieldInProof_22 (∏ i, x i) ∈ D.isUnitGtElim (L * w)
  | 0, _, _ => by simpa using D.mvPolynomialMemIdeal
  | L + 1, x, hx => by
    rw [Fin.prod_univ_succ, map_mul]
    refine D.iSupMonoLe (le_of_eq (by push_cast; ring))
        (D.idealBound_5 _ _ (Submodule.mul_mem_mul (hx 0)
      (prodMemMul_2 (fun i => x i.succ) fun i => hx i.succ)))

private theorem mulMemAdd_14 {M : Submodule (PrimeFieldClosure p) D.Field} {a b : ℝ} {x y : D.Field}
    (hx : x ∈ M * D.isUnitGtElim a)
    (hy : y ∈ D.isUnitGtElim b) : x * y ∈ M * D.isUnitGtElim (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact (mul_le_mul' le_rfl (D.idealBound_5 a b) : _ ≤ _) h

private theorem mulMemPow_2 {M : Submodule (PrimeFieldClosure p) D.Field} {m : ℕ} {a b : ℝ}
    {x y : D.Field}
    (hx : x ∈ M * D.isUnitGtElim a) (hy : y ∈ M ^ m * D.isUnitGtElim b) : x * y ∈ M ^ (m + 1) * D.isUnitGtElim (a + b) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_mul_mul_comm, ← pow_succ'] at h
  exact (mul_le_mul' le_rfl (D.idealBound_5 a b) : _ ≤ _) h

private theorem powLeMul_34 {M : Submodule (PrimeFieldClosure p) D.Field} {c : ℝ} (h : M ≤ D.isUnitGtElim c) :
    ∀ m : ℕ, M ^ m ≤ D.isUnitGtElim (m * c)
  | 0 => by simpa using Submodule.one_le.2 D.mvPolynomialMemIdeal
  | m + 1 => by
    rw [pow_succ]
    exact (mul_le_mul' (powLeMul_34 h m) h).trans ((D.idealBound_5 _ _).trans
      (D.iSupMonoLe (le_of_eq (by push_cast; ring))))

private theorem supportEqFinsupp (M : Submodule (PrimeFieldClosure p) D.Field) {k w : ℝ} (u : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β))
    (hu : u ∈ submoduleDep p _ (PrimeFieldClosure p) 1 1) : ∀ (L : ℕ) (r v : Fin L → MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β)),
    (∀ i, r i ∈ submoduleDep p _ (PrimeFieldClosure p) 1 k) → (∀ i, v i ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (k + 1)) →
    (∀ i, D.subfieldInProof_22 (u * r i + v i) ∈ D.isUnitGtElim w) → (∀ i, D.subfieldInProof_22 (u * r i) ∈ D.isUnitGtElim w) →
    (∀ i, D.subfieldInProof_22 (v i) ∈ M * D.isUnitGtElim w) → ∀ e m : ℕ, e + m = L →
    ∃ W ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (L * (k + 1) - e),
      D.subfieldInProof_22 (∏ i, (u * r i + v i) - u ^ e * W) ∈ M ^ m * D.isUnitGtElim (L * w) := by
  intro L
  induction L with
  | zero =>
    intro r v _ _ _ _ _ e m h
    obtain ⟨rfl, rfl⟩ : e = 0 ∧ m = 0 := by omega
    exact ⟨1, depMembership_2 (by simp), by simp⟩
  | succ L ih =>
    intro r v hr hvImpl hx valueNeZero_14 hExpIdentity_5 e m h
    have hx' : ∀ i, u * r i + v i ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (k + 1) := fun i =>
      add_mem (qMemDep (mulMemDep hu (hr i)) (by linarith)) (hvImpl i)
    rcases e with _ | e
    · refine ⟨∏ i, (u * r i + v i), ?_, by simp⟩
      have := prodMemSubmoduleDep (fun i => u * r i + v i) hx'
      simpa using this
    rcases m with _ | m
    · refine ⟨0, zero_mem _, ?_⟩
      rw [mul_zero, sub_zero, pow_zero, one_mul]
      exact D.prodMemMul_2 _ hx
    obtain ⟨W₁, hW₁, h₁⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => hvImpl _)
      (fun i => hx _) (fun i => valueNeZero_14 _) (fun i => hExpIdentity_5 _) e (m + 1) (by omega)
    obtain ⟨W₂, hW₂, h₂⟩ := ih (fun i => r i.succ) (fun i => v i.succ) (fun i => hr _)
        (fun i => hvImpl _)
      (fun i => hx _) (fun i => valueNeZero_14 _) (fun i => hExpIdentity_5 _) (e + 1) m (by omega)
    refine ⟨r 0 * W₁ + v 0 * W₂, add_mem ?_ ?_, ?_⟩
    · exact qMemDep (mulMemDep (hr 0) hW₁) (by push_cast; linarith)
    · exact qMemDep (mulMemDep (hvImpl 0) hW₂) (by push_cast; linarith)
    have e1 : ∏ i, (u * r i + v i) - u ^ (e + 1) * (r 0 * W₁ + v 0 * W₂) =
        (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ e * W₁) * (u * r 0) +
          v 0 * (∏ i : Fin L, (u * r i.succ + v i.succ) - u ^ (e + 1) * W₂) := by
      rw [Fin.prod_univ_succ]
      ring
    rw [e1, map_add]
    refine add_mem ?_ ?_
    · rw [map_mul D.subfieldInProof_22 _ (u * r 0)]
      exact (mul_le_mul' le_rfl (D.iSupMonoLe (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.mulMemAdd_14 h₁ (valueNeZero_14 0))
    · rw [map_mul D.subfieldInProof_22 (v 0)]
      exact (mul_le_mul' le_rfl (D.iSupMonoLe (le_of_eq (by push_cast; ring))) : _ ≤ _)
        (D.mulMemPow_2 (hExpIdentity_5 0) h₂)

private theorem addLtCard {n N T c constantZeroImpl : ℕ} (hT : 1 ≤ T) (hB0 : constantZeroImpl ≤ T)
    (hc : 4 * (n + 1) * (n * N + 1) * T + n * N + N + 1 ≤ c) :
    1 ≤ (n * N + 1) * T ∧ 2 * ((n * N + 1) * T) ≤ c ∧ n * constantZeroImpl * N ≤ (n * N + 1) * T ∧
      n * T - n * constantZeroImpl + (n * constantZeroImpl + n * (2 * ((n * N + 1) * T) - 1)) ≤ c ∧
      2 * ((n * N + 1) * T) + n * N * (2 * ((n * N + 1) * T)) + (n * T - n * constantZeroImpl) * N ≤ 2 * c ^ 2 ∧
      c ^ 2 + n * (2 * ((n * N + 1) * T)) * N ≤ 2 * c ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, s = n * N + 1 := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = s * T := ⟨_, rfl⟩
  rw [← hs, mul_assoc (4 * (n + 1)), ← hX] at hc
  rw [← hs, ← hX]
  have hs1 : 1 ≤ s := by omega
  have isometryInProof_8 : T ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ hs1
  have hSumMemSupport : s ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_right _ hT
  have h4 : 4 * (n + 1) * X = 4 * (n * X) + 4 * X := by ring
  have hnB : n * constantZeroImpl ≤ n * T := Nat.mul_le_mul_left _ hB0
  have hLogBound_39 : n * T ≤ n * X := Nat.mul_le_mul_left _ isometryInProof_8
  have hnN : n * N < s := by omega
  have hNX : n * N * X ≤ s * X := Nat.mul_le_mul_right _ hnN.le
  have h3 : n * constantZeroImpl * N ≤ X := by
    calc n * constantZeroImpl * N ≤ n * T * N := Nat.mul_le_mul_right _ hnB
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have hn2 : n * (2 * X - 1) ≤ 2 * (n * X) := by
    rw [Nat.mul_sub, mul_one]
    have : n * (2 * X) = 2 * (n * X) := by ring
    omega
  have hcc : 16 * (s * X) ≤ c * c := by
    have := Nat.mul_le_mul (show 4 * X ≤ c by omega) (show 4 * s ≤ c by omega)
    nlinarith
  have hMulEqLeMulOfPosLeft_3 : X ≤ s * X := Nat.le_mul_of_pos_left _ hs1
  have hadmImpl : (n * T - n * constantZeroImpl) * N ≤ X := by
    calc (n * T - n * constantZeroImpl) * N ≤ n * T * N := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = n * N * T := by ring
      _ ≤ s * T := Nat.mul_le_mul_right _ hnN.le
      _ = X := hX.symm
  have e1 : n * N * (2 * X) = 2 * (n * N * X) := by ring
  have e2 : n * (2 * X) * N = 2 * (n * N * X) := by ring
  rw [sq]
  refine ⟨by rw [hX]; exact Nat.mul_le_mul hs1 hT, by omega, h3, by omega, by omega, by omega⟩

private theorem dataAtMembership (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field)
    (h𝒞 : D.LenSubfieldCondition 𝒞) {a : ℕ}
    (ha : a < D.len) (lenInProof_12 : D.ContainsSpecialLinearNumberField 𝒞 a) {d : ℕ} (hd : d ≤ D.matrixIdentityLen)
    {A : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β)}
    (hA : A ∈ submoduleDep p _ (PrimeFieldClosure p) 1 d)
    (hy : D.subfieldInProof_22 A ∈ (𝒞 a ⊔ D.evalEqZero_4) ^ ((D.H + 2) ^ a) * D.isUnitGtElim (D.polynomialMvPolynomial_7 a)) :
    D.subfieldInProof_34 (D.T A) ∈ D.dataAt (3 * a + 1) := by
  have hn := D.nStrictBound
  have hpullImpl := D.primeCharP_2 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨constantZeroImpl, hB0⟩ : ∃ constantZeroImpl, constantZeroImpl = (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.polynomialMvPolynomial_7 a := ⟨_, rfl⟩
  have hConstantZeroIdentity_2 : constantZeroImpl ≤ D.matrixIdentityLen := by rw [hB0]; have := D.powBoundInProof_149 ha.le; omega
  have htop : 1 ≤ D.matrixIdentityLen := by
    have : 0 < D.matrixIdentityLen := by unfold matrixIdentityLen matrixIdentity_59; positivity
    omega
  have hc := D.addBound_59
  have hq : 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen + D.n * D.N + D.N + 1 ≤ D.c :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < D.t + 1)) hc
  obtain ⟨hb1, hbc, heN, hEcImpl, hK1, hK2⟩ := addLtCard htop hConstantZeroIdentity_2 hq
  obtain ⟨b, hb⟩ : ∃ b, b = (D.n * D.N + 1) * D.matrixIdentityLen := ⟨_, rfl⟩
  rw [← hb] at hb1 hbc heN hEcImpl hK1 hK2
  have hLeTransIdentity_55 : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.hPowBound_30
  have hEqInProof_35 : D.matrixIdentityLen ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hByIdentity_172 : 𝒞 a ≤ D.isUnitGtElim D.k := by
    rcases a with _ | a
    · rw [h𝒞.1]; exact bot_le
    · exact (h𝒞.2.1 a (by omega)).1
  have hkN : (D.k : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have integerInProof_15 : ((D.N * D.k : ℕ) : ℝ) ≤ ((D.N + 1) * D.k : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hAddIdentity_49 : 𝒞 a ⊔ D.evalEqZero_4 ≤ D.isUnitGtElim ((D.N + 1) * D.k : ℕ) :=
    sup_le (hByIdentity_172.trans (D.iSupMonoLe hkN)) (D.mulBoundInProof_45.trans (D.iSupMonoLe integerInProof_15))
  have hyBImpl : D.subfieldInProof_22 A ∈ D.isUnitGtElim constantZeroImpl := by
    have := (mul_le_mul' (D.powLeMul_34 hAddIdentity_49 _) le_rfl : _ ≤ _) hy
    exact D.iSupMonoLe (le_of_eq (by rw [hB0]; push_cast; ring)) (D.idealBound_5 _ _ this)
  obtain ⟨LatticeSubmoduleCondition, hAevalGtElim, hOneComp⟩ := D.mvPolynomialIdentity_29 hyBImpl
  have hConstantZeroEqMulLeMulLeft : D.n * constantZeroImpl ≤ D.mvPolynomialInProof_80 := Nat.mul_le_mul_left _ hConstantZeroIdentity_2
  have htrImpl := D.transfer (b := b) (e := D.n * constantZeroImpl) hb1 (hbc.trans (by nlinarith [hLeTransIdentity_55])) heN
    (qMemDep hA (by exact_mod_cast hd.trans hEqInProof_35))
    (qMemDep hAevalGtElim (by rw [hb]; exact_mod_cast Nat.mul_le_mul_left _ hConstantZeroIdentity_2)) hOneComp.symm
  have hQ := lenInProof_12 _ hy (LatticeSubmoduleCondition * D.subfieldInProof_12 ^ (D.mvPolynomialInProof_80 - D.n * constantZeroImpl)) (by
    rw [map_mul, hOneComp, map_pow]
    conv_rhs => rw [← Nat.add_sub_cancel' hConstantZeroEqMulLeMulLeft, pow_add]
    ring)
  have hDifferentiableOnStrictBound : D.mvPolynomialElimInr D.subfieldInProof_12 ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.N :=
    (D.primeCharP_2 _ (Sum.inl_injective.comp Sum.inl_injective)).1 1 D.N _
      (by rw [Pi.one_comp]; exact CardPrimeCondition_3.denMembership hn D.den D.hDenLeN)
  have hE : D.mvPolynomialElimInr D.subfieldInProof_12 ^ ((D.mvPolynomialInProof_80 - D.n * constantZeroImpl) + (D.n * constantZeroImpl + D.n * (2 * b - 1))) *
      D.subfieldInProof_34 (D.T A) ∈ (D.dataAt (3 * a) ⊔ D.submoduleSubfield_9) * submoduleDep p _ (PrimeFieldClosure p) 1
          ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    have e2 : D.mvPolynomialElimInr D.subfieldInProof_12 ^ ((D.mvPolynomialInProof_80 - D.n * constantZeroImpl) + (D.n * constantZeroImpl + D.n * (2 * b - 1))) *
        D.subfieldInProof_34 (D.T A) = (D.mvPolynomialElimInr D.subfieldInProof_12 ^ (D.n * constantZeroImpl + D.n * (2 * b - 1)) * D.subfieldInProof_34
            (D.T A) -
          D.mvPolynomialElimInr D.subfieldInProof_12 ^ (D.n * (2 * b)) * D.mvPolynomialElimInr LatticeSubmoduleCondition) * D.mvPolynomialElimInr
              D.subfieldInProof_12 ^ (D.mvPolynomialInProof_80 - D.n * constantZeroImpl) +
        D.mvPolynomialElimInr (LatticeSubmoduleCondition * D.subfieldInProof_12 ^ (D.mvPolynomialInProof_80 - D.n * constantZeroImpl)) * D.mvPolynomialElimInr
            D.subfieldInProof_12 ^ (D.n * (2 * b)) := by
      rw [map_mul, map_pow]
      ring
    rw [e2]
    refine add_mem (xMemDep le_sup_right ?_
      (Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.mulMemDep_2 htrImpl (powMemDep hDifferentiableOnStrictBound _)))
      (xMemDep le_rfl ?_ (Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.mulMemDep_2 hQ
          (powMemDep hDifferentiableOnStrictBound _)))
    · rw [mvPolynomialInProof_80]; exact_mod_cast hK1
    · exact_mod_cast hK2
  have hdc : d + (D.n * D.N + D.N + 1) ≤ D.c := by
    have : D.matrixIdentityLen ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen :=
        Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hBc : D.subfieldInProof_34 (D.T A) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.c := by
    have h1 := D.natDegreeLeAdd 1 1 _ A zero_le_one (fun _ => by simp) hA
    refine qMemDep (hpullImpl.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    rw [one_mul]; exact_mod_cast hdc
  have hBMemSubmoduleDep : D.subfieldInProof_34 (D.T A) ∈ submoduleDep p _ (PrimeFieldClosure p) D.τ D.c := by
    have h0 := CardPrimeCondition_3.aMemMul (ω := D.τ ∘ Sum.inl) (Nat.cast_nonneg D.t)
        (fun l => (D.hValueNonneg_11 _).2) hA
    have h1 := D.natDegreeLeAdd (D.τ ∘ Sum.inl) D.t _ A (Nat.cast_nonneg _) (fun l => D.hValueNonneg_11 _) h0
    refine qMemDep (hpullImpl.1 D.τ _ _ h1) ?_
    have h2 : D.t * (d + (D.n * D.N + D.N + 1)) ≤ D.c := by
      have : D.t * (d + (D.n * D.N + D.N + 1)) ≤
          (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen + D.n * D.N + D.N + 1) := by
        have : D.matrixIdentityLen ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen :=
            Nat.le_mul_of_pos_left _ (by positivity)
        exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
      omega
    have h3 : ((D.t * (d + (D.n * D.N + D.N + 1)) : ℕ) : ℝ) ≤ D.c := by exact_mod_cast h2
    push_cast at h3 ⊢
    linarith
  exact D.bMemDataAt (j := 3 * a) (by omega)
      (by rw [mvPolynomialInProof_80]; exact hEcImpl) le_rfl hBc hBMemSubmoduleDep hE

theorem prodMemDataAt (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.LenSubfieldCondition 𝒞) {a : ℕ}
    (ha : a < D.len)
    (lenInProof_12 : D.ContainsSpecialLinearNumberField 𝒞 a) (P R : Fin ((D.H + 1) * (D.H + 2) ^ a) → MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β))
    (hP : ∀ i, P i ∈ submoduleDep p _ (PrimeFieldClosure p) (D.τ ∘ .inl) (D.γ a) ∧ P i ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.k ∧
      R i ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.k ∧
      D.subfieldInProof_22 (P i - aevalIdentityInl_2 p (PrimeFieldClosure p) D.n (D.u a) * R i) ∈ (𝒞 a ⊔ D.evalEqZero_4) * D.isUnitGtElim D.k) :
    D.subfieldInProof_34 (D.T (∏ i, P i)) ∈ D.dataAt (3 * a + 2) := by
  have hn := D.nStrictBound
  have h31 : (3 * a + 1) % 3 = 1 := by omega
  have h3a : (3 * a + 1) / 3 = a := by omega
  have hpullImpl := D.primeCharP_2 (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective
  obtain ⟨L, hL⟩ : ∃ L, L = (D.H + 1) * (D.H + 2) ^ a := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = D.H * (D.H + 2) ^ a := ⟨_, rfl⟩
  have hw : D.k + 1 ≤ D.matrixIdentity_59 ∧ (D.N + 1) * D.k ≤ D.matrixIdentity_59 ∧ (D.N + 1) * (D.k + 1) ≤ D.matrixIdentity_59 := by
    unfold matrixIdentity_59
    exact ⟨by nlinarith, Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _),
        Nat.mul_le_mul_right _ (Nat.le_succ _)⟩
  have primeFactorsInProof_7 : L * D.matrixIdentity_59 ≤ D.polynomialMvPolynomial_7 a := by
    have h1 := D.matrixIdentityBound ha
    have h2 : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : L * D.matrixIdentity_59 ≤ D.matrixIdentity_59 * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [hL, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    omega
  have hValuedStrictBound := D.powBoundInProof_149 ha.le
  have hAddEqBy_32 : L * (D.k + 1) ≤ D.matrixIdentityLen := by
    have := Nat.mul_le_mul_left L hw.1
    omega
  have hq : D.matrixIdentityLen + (D.n * D.N + D.N + 1) ≤ D.c := by
    have h1 := D.addBound_59
    have : D.matrixIdentityLen ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen :=
        Nat.le_mul_of_pos_left _ (by positivity)
    have := Nat.le_mul_of_pos_left (4 * (D.n + 1) *
        (D.n * D.N + 1) * D.matrixIdentityLen + D.n * D.N + D.N + 1)
      (by omega : 0 < D.t + 1)
    omega
  have hLeTransIdentity_55 : D.c ≤ D.k' := le_trans (Nat.le_self_pow (by norm_num) _) D.hPowBound_30
  obtain ⟨ub, hubImpl⟩ : ∃ ub, ub = aevalIdentityInl_2 p (PrimeFieldClosure p) D.n (β := β) (D.u a) := ⟨_, rfl⟩
  simp only [← hubImpl] at hP
  have hSubmoduleDepEqBy_4 : ub ∈ submoduleDep p _ (PrimeFieldClosure p) 1 1 := by
    rw [hubImpl, Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.grpOverInl]
    exact CardPrimeCondition_3.depMembership_4 hn _
  have hPowIdentity_220 : ∀ (j : ℕ) W, D.T (ub ^ j * W) = ub ^ j * D.T W := by
    intro j W
    rw [hubImpl, Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.pullInl, ← map_pow, D.topLeMapMatrix]
  have hSubfieldEqGrpOver : D.subfieldInProof_34 ub = grpOver p _ (PrimeFieldClosure p) (X (D.surjectiveIffValuation (3 * a + 1))) := by
    have hplImpl : D.surjectiveIffValuation (3 * a + 1) = .inl (.inl (D.u a)) := by
      simp only [surjectiveIffValuation, h31, h3a, ↓reduceIte]
    rw [hplImpl, hubImpl, Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.grpOverInl, subfieldInProof_34, hpullImpl.2.2.2.1, rename_X]
  have complexInProof_8 : D.isUnitGtElim D.k ≤ D.isUnitGtElim D.matrixIdentity_59 :=
      D.iSupMonoLe (by exact_mod_cast (Nat.le_succ _).trans hw.1)
  have hgen : ∀ {c : ℕ} {A : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β)}, A ∈ submoduleDep p _ (PrimeFieldClosure p) 1 c → (D.N + 1) * c ≤
      D.matrixIdentity_59 →
      D.subfieldInProof_22 A ∈ D.isUnitGtElim D.matrixIdentity_59 := fun hA algebraMapInProof_149 =>
    D.iSupMonoLe (by exact_mod_cast algebraMapInProof_149) (D.addMembership_6 hA)
  have valueNeZero_14 : ∀ i, ub * R i ∈ submoduleDep p _ (PrimeFieldClosure p) 1 ((D.k + 1 : ℕ) : ℝ) := fun i =>
    qMemDep (mulMemDep hSubmoduleDepEqBy_4 (hP i).2.2.1) (by push_cast; linarith)
  obtain ⟨W, hW, hdiff⟩ := D.supportEqFinsupp (𝒞 a ⊔ D.evalEqZero_4) (k := D.k) (w := D.matrixIdentity_59) ub hSubmoduleDepEqBy_4 _ R
    (fun i => P i - ub * R i) (fun i => (hP i).2.2.1)
    (fun i => sub_mem (qMemDep (hP i).2.1 (by linarith))
        (qMemDep (valueNeZero_14 i) (by push_cast; linarith)))
    (fun i => by rw [show ub * R i + (P i - ub * R i) = P i by ring]; exact hgen (hP i).2.1 hw.2.1)
    (fun i => hgen (valueNeZero_14 i) hw.2.2) (fun i => (mul_le_mul' le_rfl complexInProof_8 : _ ≤ _) (hP i).2.2.2) e
        ((D.H + 2) ^ a)
    (by rw [he]; ring)
  rw [Finset.prod_congr rfl fun i _ => show ub * R i + (P i - ub * R i) = P i by ring] at hdiff
  obtain ⟨A, hA⟩ : ∃ A, A = ∏ i, P i - ub ^ e * W := ⟨_, rfl⟩
  rw [← hA] at hdiff
  have hsplit : ∏ i, P i = ub ^ e * W + A := by rw [hA]; ring
  have indepInProof_39 : ((L : ℕ) : ℝ) * D.k ≤ ((L * (D.k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hAevalEqMulLeMulRight : A ∈ submoduleDep p _ (PrimeFieldClosure p) 1 ((L * (D.k + 1) : ℕ) : ℝ) := by
    rw [hA]
    refine sub_mem (qMemDep (prodMemSubmoduleDep _ fun i => (hP i).2.1)
        (by rw [← hL]; exact indepInProof_39))
      (qMemDep (mulMemDep (powMemDep hSubmoduleDepEqBy_4 e) hW) ?_)
    rw [← hL]; push_cast; linarith
  have hB := D.dataAtMembership 𝒞 h𝒞 ha lenInProof_12 hAddEqBy_32 hAevalEqMulLeMulRight
    ((mul_le_mul' le_rfl (D.iSupMonoLe (by rw [← hL]; exact_mod_cast primeFactorsInProof_7)) : _ ≤ _) hdiff)
  have hXMemBound : ∀ x, x ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.k' → x ∈ submoduleDep p _ (PrimeFieldClosure p) D.τ (D.bound (3 * a + 1)) →
      x ∈ (Submodule.span (PrimeFieldClosure p) {grpOver p _ (PrimeFieldClosure p) (X (D.surjectiveIffValuation (3 * a + 1))) ^ D.eeInProof (3 * a + 1)} ⊔
          D.submoduleSubfield_9 ⊔
        D.dataAt (3 * a + 1)) * submoduleDep p _ (PrimeFieldClosure p) 1 D.k' → x ∈ D.dataAt (3 * a + 2) := by
    intro x h1 h2 h3
    unfold dataAt submoduleSubfield_6
    exact Arithmetic.WittVectorMethod.IntegerPointTransfer.xMemArithmetic h1 h2 fun _ => h3
  have hdegImpl : ∀ {d : ℝ} {F : MatrixCoeffCarrier (PrimeFieldClosure p) D.n (α ⊕ β)}, F ∈ submoduleDep p _ (PrimeFieldClosure p) 1 d → d ≤ D.matrixIdentityLen →
      D.subfieldInProof_34 (D.T F) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D.k' := by
    intro d F hF hd
    have h1 := D.natDegreeLeAdd 1 1 _ F zero_le_one (fun _ => by simp) hF
    refine qMemDep (hpullImpl.1 1 _ _ (by rw [Pi.one_comp]; exact h1)) ?_
    have : ((D.matrixIdentityLen + (D.n * D.N + D.N + 1) : ℕ) : ℝ) ≤ D.k' := by exact_mod_cast hq.trans hLeTransIdentity_55
    push_cast at this ⊢
    linarith
  refine hXMemBound _ (hdegImpl (prodMemSubmoduleDep _ fun i => (hP i).2.1) ?_) ?_ ?_
  · have : ((L * D.k : ℕ) : ℝ) ≤ D.matrixIdentityLen := by
      exact_mod_cast (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hAddEqBy_32
    rw [← hL]; push_cast at this ⊢; linarith
  · have h1 := D.natDegreeLeAdd (D.τ ∘ Sum.inl) D.t _ _ (Nat.cast_nonneg _) (fun l => D.hValueNonneg_11 _)
      (prodMemSubmoduleDep _ fun i => (hP i).1)
    refine qMemDep (hpullImpl.1 D.τ _ _ h1) (le_of_eq ?_)
    simp only [bound, h31, h3a, ↓reduceIte]
    push_cast
    ring
  · rw [hsplit, map_add, hPowIdentity_220, map_add, map_mul, map_pow, hSubfieldEqGrpOver,
      show D.eeInProof (3 * a + 1) = e by simp only [eeInProof, h31, h3a, ↓reduceIte, he]]
    refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _))) (hdegImpl hW ?_)) (xMemDep_2 (Nat.cast_nonneg _)
        (Submodule.mem_sup_right hB))
    have : ((L * (D.k + 1) : ℕ) : ℝ) ≤ D.matrixIdentityLen := by exact_mod_cast hAddEqBy_32
    rw [← hL]; push_cast at this ⊢; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition

end

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : DataImpl p α β κ)

private theorem algebraMapIdentity_228 {r w : D.Field} (hr : r ∈ D.evalEqZero_4)
    (hw : w ∈ D.isUnitGtElim D.matrixIdentityLen) :
    ∃ Q : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.subfieldInProof_12 ^ D.mvPolynomialInProof_80 * (r * w) ∧
      D.mvPolynomialElimInr Q ∈ (D.dataAt 0 ⊔ D.submoduleSubfield_9) * submoduleDep p _ (PrimeFieldClosure p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.matrixIdentityLen ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.matrixIdentityLen ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen := by
      calc (D.n * D.N + 1) * D.matrixIdentityLen = 1 * ((D.n * D.N + 1) * D.matrixIdentityLen) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.matrixIdentityLen) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.matrixIdentityLen + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.addBound_59)
  have hkkImpl : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.matrixIdentityLen := by
      have hw : D.k ≤ D.matrixIdentity_59 := by
        unfold matrixIdentity_59
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold matrixIdentityLen
      calc D.k ≤ D.matrixIdentity_59 := hw
        _ ≤ 2 * D.matrixIdentity_59 := by omega
        _ ≤ 2 * D.matrixIdentity_59 * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.matrixIdentityLen ≤ (D.n * D.N + 1) * D.matrixIdentityLen := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.hPowBound_30)))
  obtain ⟨Z, -, hInrEqElim, hZImpl⟩ := D.monicEqZero hr hkkImpl
  obtain ⟨O, hO, hProdEqBy_2⟩ := D.mvPolynomialIdentity_29 hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, hInrEqElim, hProdEqBy_2, mvPolynomialInProof_80]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right hZImpl) ?_
  have hO' : D.mvPolynomialElimInr O ∈ submoduleDep p _ (PrimeFieldClosure p) 1 ((D.n * D.N + 1) * D.matrixIdentityLen : ℕ) :=
    ((D.primeCharP_2 (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine Arithmetic.V.DegreeOneTransfer.MemMulMemMulInductionOnTheory.qMemDep hO' ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5

theorem powZeroPowOne (𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field) (h𝒞 : D.LenSubfieldCondition 𝒞) : D.ContainsSpecialLinearNumberField 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.isUnitGtElim (D.polynomialMvPolynomial_7 0) ≤ D.isUnitGtElim D.matrixIdentityLen :=
    D.iSupMonoLe (by
      exact_mod_cast Nat.le_of_add_right_le (D.powBoundInProof_149 (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.subfieldInProof_12 ^ D.mvPolynomialInProof_80 * y ∧
      D.mvPolynomialElimInr Q' ∈ (D.dataAt 0 ⊔ D.submoduleSubfield_9) * submoduleDep p _ (PrimeFieldClosure p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.algebraMapIdentity_228 hr (hle hw)) ?_
    rintro x z ⟨tgtInProof, hx, hQx⟩ ⟨subringInProof_60, hz, hQz⟩
    exact ⟨tgtInProof + subringInProof_60, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition

end
