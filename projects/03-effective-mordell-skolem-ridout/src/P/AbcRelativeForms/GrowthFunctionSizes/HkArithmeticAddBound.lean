import P.AbcRelativeForms.GrowthFunctionSizes.AddBound
import P.EffectiveVojtaInequality.ModelProximityRelations.MonNum
import P.FixedDegreeWittMethod.CharacteristicPElimination.PrimeCharP

open scoped BigOperators
noncomputable section

namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.IntegerPointTransfer Arithmetic.V.DegreeOneTransfer
  Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory Arithmetic.V.EffectiveForm.ModelProximityRelations.RelationsRenameRenameTheory

set_option maxHeartbeats 4000000 in
private theorem hkArithmetic {G : ℕ → ℕ}
    (hc : ∀ d N n k a a' κ E : ℕ, d * (E + E * N + κ * a') ≤ G (d + N + n + k + a + a' + κ + E))
    (hdegImpl : ∀ d N n k a a' κ E s primeWittVector : ℕ,
      primeWittVector ≤ (d + a' + (d * (E + E * N) + κ + 1) + s + 2) ^ 4 →
      1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
        d * (k + (E * N + κ * a' + k) + E) + primeWittVector ≤ G (d + N + n + k + a + a' + κ + E + s)) :
    PrimeDenCondition G := by
  intro d N n k a a' κ E hn
  refine ⟨d * (E + E * N + κ * a'), hc d N n k a a' κ E, fun Γ k' hk' => ?_⟩
  obtain ⟨primeWittVector, hAddBound_22, hD⟩ :=
    Arithmetic.V.GrowthSteps.powGt_21 d a' (d * (E + E * N) + κ + 1) (fun i => Γ i)
  rw [Fin.sum_univ_eq_sum_range (fun j => Γ j) d] at hAddBound_22
  have hk₀ := (hdegImpl d N n k a a' κ E _ primeWittVector hAddBound_22).trans hk'
  clear hk'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden hmonImpl hsurj hτ hsmImpl hkill hValueNonneg_24 hγ
    x hx
  obtain ⟨-, -, -, overInProof_24, -⟩ := Arithmetic.V.arithmeticSubmoduleMatrix p K (m + 1)
  have hk1Impl : 1 ≤ k' := by omega
  have hkkImpl : k ≤ k' := by omega
  have hAddBound_22 : (primeWittVector : ℝ) ≤ k' := by exact_mod_cast (show primeWittVector ≤ k' by omega)
  have hA1 : (d : ℝ) * (E + k) ≤ k' := by exact_mod_cast (show d * (E + k) ≤ k' by omega)
  have hA2 : (2 * E * (N + 1) + a + k + E + d * (E + k + 1) : ℝ) ≤ k' := by
    exact_mod_cast (show 2 * E * (N + 1) + a + k + E + d * (E + k + 1) ≤ k' by omega)
  have hA3 : (d * (k + (E * N + κ * a' + k) + E) + primeWittVector : ℝ) ≤ k' := by
    exact_mod_cast (show d * (k + (E * N + κ * a' + k) + E) + primeWittVector ≤ k' by omega)
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hSubtypeDistinct : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  have ht0Impl : 0 ≤ t := (inlInProof_57 (.inr (.inl 0))).trans (hτ _).2
  have hs₀ : (0 : ℝ) ≤ d * (k + (E * N + κ * a' + k) + E) := by positivity
  unfold SubmoduleDenCondition at hkill
  choose 𝒳 formHkill depInProof_149 hloc form hMatrixIdentity_20 formHkill_3 formHkill_2 using hkill
  set τ' := fun q : ArithmeticCarrier_2 α β μ × Fin d => τ q.1 with hτ'
  set U : ℕ → Unit → idealMvPowerSeries K (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) := fun j _ =>
    (∏ i, grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
        (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
      (if j = 0 then 1 else Γ (j - 1)) with hU
  set subringInProof_13 := submoduleInProof_15 p K (m + 1) k' (mvPolynomialInProof_153 p K (m + 1) den num e u a E mon) with hLogBound
  set Z := fun j => null p K (m + 1) k' (mvPolynomialInProof_153 p K (m + 1) den num e u a E mon) τ' γ U j with hZImpl
  have hx' : ∀ Q ∈ Z (d + 1), ev K (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) x Q = 0 := hx
  set MatrixAevalIffCondition := fun i : Fin d => grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 1), i)) with hBaseMembership
  set subringInProof_16 := fun i : Fin d => grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 0), i)) with insertOnePoint
  set IsUltrametricDistFderivIdentity := fun i : Fin d => grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 2), i)) with hUbImpl
  set submoduleInProof_29 := fun i : Fin d => grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
      (X (.inr (.inl 3), i)) with hsizeInProof_2
  set ub := fun i : Fin d => grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
      (X (.inl (.inl u), i)) with hubImpl
  set IsIntegralIsIntegralAlgebraMap := fun i : Fin d => grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
    (rename (fun l => inlInProof_7 (μ := μ) i (Sum.inl l)) (map (wittVector_25 K m) (den i))) with renameInl_12
  set CoeffWeightedHomogeneousComponent := fun i : Fin d => grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
    (rename (fun s => inlInProof_7 (μ := μ) i (Sum.inl (e s))) (form i)) with renameInl_11
  set P := fun i : Fin d => pull p K (m + 1) (inlInProof_7 (μ := μ) (α := α) (β := β) i) with hP
  set V := fun i : Fin d => (𝒳 i).map (P i).toLinearMap with hV
  have hU0Impl : U 0 () = ∏ i, IsUltrametricDistFderivIdentity i := by simp only [hU, hUbImpl, ↓reduceIte, pow_one]
  have hUs : ∀ j, U (j + 1) () = (∏ i, submoduleInProof_29 i) ^ Γ j := fun j => by
    simp only [hU, hsizeInProof_2, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hX1 : ∀ (l : ArithmeticCarrier_2 α β μ) (i : Fin d),
      grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (l, i)) ∈ submoduleDep p _ K 1 1 :=
    fun l i => depMembership_4 m 1 (l, i) zero_le_one
  have hArithmeticCarrier : ∀ (l : ArithmeticCarrier_2 α β μ) (i : Fin d),
      grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (l, i)) ∈ submoduleDep p _ K τ' (τ l) :=
    fun l i => depMembership_4 m τ' (l, i) (inlInProof_57 l)
  have hSubmoduleDepIdentity_5 : ∀ i, IsIntegralIsIntegralAlgebraMap i ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 N := fun i => by
    refine depBound_5 ?_ (grpOverMemSubmoduleDep_2 m
      (rename (fun l => inlInProof_7 (μ := μ) i (Sum.inl l)) (map (wittVector_25 K m) (den i))) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le (fun l => inlInProof_7 (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((mvPolynomialLeTotalDegree (wittVector_25 K m) (den i)).trans (hden i))
    rw [one_mul]
    exact_mod_cast h1
  have hSubmoduleDepIdentity_4 : ∀ i, IsIntegralIsIntegralAlgebraMap i ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K τ' (t * N) :=
      fun i => by
    refine depBound_5 ?_ (grpOverMemSubmoduleDep_2 m
      (rename (fun l => inlInProof_7 (μ := μ) i (Sum.inl l)) (map (wittVector_25 K m) (den i))) τ' t ht0Impl fun l
          _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le (fun l => inlInProof_7 (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((mvPolynomialLeTotalDegree (wittVector_25 K m) (den i)).trans (hden i))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) ht0Impl
  have hSubmoduleDepIdentity_6 : ∀ i, CoeffWeightedHomogeneousComponent i ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 κ := fun i => by
    refine depBound_5 ?_ (grpOverMemSubmoduleDep_2 m
      (rename (fun s => inlInProof_7 (μ := μ) i (Sum.inl (e s))) (form i)) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le (fun s => inlInProof_7 (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (formHkill_3 i).totalDegree_le
    rw [one_mul]
    exact_mod_cast h1
  have hSubmoduleDepIdentity_8 : ∀ i, CoeffWeightedHomogeneousComponent i ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K τ' (t * κ) :=
      fun i => by
    refine depBound_5 ?_ (grpOverMemSubmoduleDep_2 m
      (rename (fun s => inlInProof_7 (μ := μ) i (Sum.inl (e s))) (form i)) τ' t ht0Impl fun l _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le (fun s => inlInProof_7 (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (formHkill_3 i).totalDegree_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) ht0Impl
  have hR1 : ∀ i, MatrixAevalIffCondition i - subringInProof_16 i * IsIntegralIsIntegralAlgebraMap i ∈ subringInProof_13 := fun i => grpOverGtInr_2 den num e u a E mon m k' hk1Impl i
  have hR2Impl : ∀ i, IsUltrametricDistFderivIdentity i - ub i ^ a * MatrixAevalIffCondition i ^ E ∈ subringInProof_13 :=
    fun i => grpOverMemSubmodule_3 den num e u a E mon m k' hk1Impl i
  have hPdeg : ∀ i (ω : ArithmeticCarrier_2 α β μ × Fin d → ℝ) (c : ℝ) A,
      A ∈ submoduleDep p (fun _ : α ⊕ β => m + 1) K (ω ∘ inlInProof_7 (μ := μ) i) c →
        P i A ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K ω c :=
    fun i => (overInProof_24 (inlInProof_7 i) (injectiveInl i)).1
  have hSubfieldIdentity_7 : ∀ i,
      (submoduleInProof_15 p K (m + 1) k (rel p K (m + 1) (den i) (num i))).map (P i).toLinearMap ≤ subringInProof_13 :=
    fun i => (Submodule.map_mono (Arithmetic.WittVectorMethod.IntegerPointTransfer.unfoldSubmoduleLe hkkImpl _)).trans
      (submoduleRel den num e u a E mon (m + 1) k' overInProof_24 i)
  have hMvPolynomialIdentity_4 : ∀ i (M : Submodule K (idealMvPowerSeries K fun _ : α ⊕ β => m + 1)) (c : ℝ) A,
      A ∈ M * submoduleDep p (fun _ : α ⊕ β => m + 1) K 1 c →
        P i A ∈
          M.map (P i).toLinearMap * submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 c := by
    intro i M c A hA
    have h1 := Submodule.mem_map_of_mem (f := (P i).toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl
        (Submodule.map_le_iff_le_comap.2 fun B hB => Submodule.mem_comap.2 (hPdeg i 1 c B hB)) h1
  have hDenIdentity_6 : ∀ i, P i (aevalIdentityInl p K (m + 1) (β := β) (den i)) = IsIntegralIsIntegralAlgebraMap i := fun i => by
    rw [denGrpOver]
    exact pullInl_2 (m + 1) overInProof_24 i Sum.inl _
  have hAsIdealIff : ∀ i, P i (aevalIdentityInl_2 p K (m + 1) (β := β) u) = ub i := fun i => by
    rw [grpOverInl, ← rename_X (R := K) (Sum.inl : α → α ⊕ β) u]
    exact (pullInl_2 (m + 1) overInProof_24 i Sum.inl (X u)).trans (by rw [rename_X]; try rfl)
  have houseInProof_7 : ∀ i, P i (grpOver p _ K (rename (fun s => Sum.inl (e s)) (form i))) = CoeffWeightedHomogeneousComponent i :=
    fun i => pullInl_2 (m + 1) overInProof_24 i _ _
  have hVLeK : ∀ i, V i ≤ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 k :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i 1 k Q (formHkill i hQ))
  have hSubmoduleDepIdentity_7 : ∀ i, V i ≤ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K τ' γ' :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i τ' γ' Q (depInProof_149 i hQ))
  have hArithmeticCarrierGtAdd : ∀ q : Fin d → idealMvPowerSeries K (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1), (∀ i, q i ∈ V i) →
      ∏ i, MatrixAevalIffCondition i ^ E * q i ∈ Z 1 := by
    intro q hq
    have hEquivIdentity_2 : ∀ i, q i ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 k :=
      fun i => hVLeK i (hq i)
    have hrep : ∀ i, ∃ B, B ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 k ∧
        MatrixAevalIffCondition i ^ E * q i - IsUltrametricDistFderivIdentity i * B ∈ subringInProof_13 * submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1
          (2 * E * (N + 1) + a + k + E) := by
      intro i
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      have hMulEqHq : P i Q = q i := hQq
      obtain ⟨B, hB, hMon_4⟩ := hloc i Q hQ
      have logHeightInProof_8 : P i B ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 k := hPdeg i 1 k B hB
      refine ⟨P i B, logHeightInProof_8, ?_⟩
      have hrel : IsIntegralIsIntegralAlgebraMap i ^ E * (q i - ub i ^ a * P i B) ∈ subringInProof_13 * submoduleDep p
          (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 k := by
        have h1 := hMvPolynomialIdentity_4 i _ k _ hMon_4
        simp only [map_mul, map_pow, map_sub] at h1
        rw [hDenIdentity_6, hAsIdealIff, hMulEqHq] at h1
        exact mul_le_mul' (hSubfieldIdentity_7 i) le_rfl h1
      have hx1 : MatrixAevalIffCondition i ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 (N + 1) :=
        depBound_5 (by linarith) (hX1 _ i)
      have hy1 : subringInProof_16 i * IsIntegralIsIntegralAlgebraMap i ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 (N + 1) :=
        depBound_5 (by linarith) (mulMemDep (hX1 _ i) (hSubmoduleDepIdentity_5 i))
      have hpowImpl := powMemDep_3 (M := subringInProof_13) (by positivity) hx1 hy1 (hR1 i) E
      have hdiff : q i - ub i ^ a * P i B ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1
          (a + k) := by
        refine sub_mem (depBound_5 (by linarith) (hEquivIdentity_2 i)) ?_
        exact depBound_5 (le_of_eq (by ring)) (mulMemDep (powMemDep (hX1 _ i) a) logHeightInProof_8)
      have e1 : MatrixAevalIffCondition i ^ E * q i - IsUltrametricDistFderivIdentity i * P i B =
          (MatrixAevalIffCondition i ^ E - (subringInProof_16 i * IsIntegralIsIntegralAlgebraMap i) ^ E) * (q i - ub i ^ a * P i B) +
            (IsIntegralIsIntegralAlgebraMap i ^ E * (q i - ub i ^ a * P i B)) * subringInProof_16 i ^ E -
              (IsUltrametricDistFderivIdentity i - ub i ^ a * MatrixAevalIffCondition i ^ E) * P i B := by ring
      have primesInProof_23 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
      rw [e1]
      refine sub_mem (add_mem ?_ ?_) ?_
      · exact xMemDep le_rfl (by linarith) (mulMemDep_2 hpowImpl hdiff)
      · exact xMemDep le_rfl (by linarith) (mulMemDep_2 hrel (powMemDep (hX1 _ i) E))
      · exact xMemDep le_rfl
          (by linarith) (mulMemDep_2 (xMemDep_2 le_rfl (hR2Impl i)) logHeightInProof_8)
    choose B hB hSubmoduleDepMembership using hrep
    have hc0 : (0 : ℝ) ≤ E + k + 1 := by positivity
    have hdiff := depMembership_11 (M := subringInProof_13) Finset.univ (fun i => MatrixAevalIffCondition i ^ E * q i)
        (fun i => IsUltrametricDistFderivIdentity i * B i) hc0
      (fun i _ => depBound_5 (by linarith) (mulMemDep (powMemDep (hX1 _ i) E) (hEquivIdentity_2 i)))
      (fun i _ => depBound_5 (by linarith) (mulMemDep (hX1 _ i) (hB i))) (fun i _ => hSubmoduleDepMembership i)
    rw [Finset.card_univ, Fintype.card_fin] at hdiff
    have hProdMembership_2 : ∏ i, IsUltrametricDistFderivIdentity i * B i ∈
        Submodule.span K {∏ i, IsUltrametricDistFderivIdentity i} * submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1
            (d * k) := by
      rw [Finset.prod_mul_distrib]
      refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
      have h1 := prodMemDep Finset.univ B (fun _ => (k : ℝ)) fun i _ => hB i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    refine xMemArithmetic (j := 0) ?_ ?_ ?_
    · have h1 := prodMemDep Finset.univ (fun i => MatrixAevalIffCondition i ^ E * q i) (fun _ => (E + k : ℝ))
        fun i _ =>
        depBound_5 (le_of_eq (by ring)) (mulMemDep (powMemDep (hX1 _ i) E) (hEquivIdentity_2 i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact depBound_5 hA1 h1
    · have h1 := prodMemDep Finset.univ (fun i => MatrixAevalIffCondition i ^ E * q i)
        (fun _ => (γ' + E * τ (.inr (.inl 1)) : ℝ)) fun i _ =>
          depBound_5 (le_of_eq (by ring)) (mulMemDep (powMemDep (hArithmeticCarrier _ i) E) (hSubmoduleDepIdentity_7 i (hq i)))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact depBound_5 hValueNonneg_24 h1
    · intro f
      cases f
      rw [hU0Impl]
      have e2 : ∏ i, MatrixAevalIffCondition i ^ E * q i =
          ∏ i, IsUltrametricDistFderivIdentity i * B i + (∏ i, MatrixAevalIffCondition i ^ E * q i - ∏ i, IsUltrametricDistFderivIdentity i * B i) := by ring
      rw [e2]
      refine add_mem (xMemDep (le_sup_left.trans le_sup_left) ?_ hProdMembership_2)
        (xMemDep (le_sup_right.trans le_sup_left) ?_ hdiff)
      · have : (d : ℝ) * k ≤ d * (E + k) := mul_le_mul_of_nonneg_left (by linarith) hd0Impl
        linarith
      · linarith
  have hztop : ∀ i, IsIntegralIsIntegralAlgebraMap i ^ E * CoeffWeightedHomogeneousComponent i ^ a' ∈
      (V i ⊔ subringInProof_13) * submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 k := fun i => by
    have h1 := hMvPolynomialIdentity_4 i _ k _ (formHkill_2 i)
    simp only [map_mul, map_pow] at h1
    rw [hDenIdentity_6, houseInProof_7, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup le_rfl (hSubfieldIdentity_7 i)) le_rfl h1
  have hInrNonneg_2 : ∏ i, MatrixAevalIffCondition i ^ E * (IsIntegralIsIntegralAlgebraMap i ^ E * CoeffWeightedHomogeneousComponent i ^ a') ∈
      (Z 1 ⊔ subringInProof_13) * submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1
          (d * (k + (E * N + κ * a' + k) + E)) := by
    have hc₁ : (0 : ℝ) ≤ E * N + κ * a' + k := by positivity
    have h1 := prodMemSubmoduleDep_3 V subringInProof_13 (Z 1) (fun i => MatrixAevalIffCondition i ^ E) (fun i => IsIntegralIsIntegralAlgebraMap i ^ E * CoeffWeightedHomogeneousComponent i ^ a')
      (c := (k : ℝ)) (c₁ := (E * N + κ * a' + k : ℝ)) (c₂ := (E : ℝ)) hk0Impl hc₁ hE0
      (fun i => (hVLeK i).trans (depBound_5 (by
        have := mul_nonneg hE0 inlInr
        have := mul_nonneg hValueNonneg_22 hSubtypeDistinct
        linarith)))
      (fun i => depBound_5 (le_of_eq (by ring)) (powMemDep (hX1 _ i) E))
      hArithmeticCarrierGtAdd hztop
      (fun i => depBound_5 (by linarith) (mulMemDep (powMemDep (hSubmoduleDepIdentity_5 i) E) (powMemDep (hSubmoduleDepIdentity_6 i) a')))
    rw [Fintype.card_fin] at h1
    exact h1
  set g := ∏ i, MatrixAevalIffCondition i ^ E * IsIntegralIsIntegralAlgebraMap i ^ E with hg
  set α' := fun (i : Fin d) (j : μ) => (form i).coeff (mon j) with hα'
  set ℓ := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b i, j, true))), i))
            with hℓ
  set tt := fun (b : Fin d → μ) (i : Fin d) =>
    grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl (b i))), i)) with httImpl
  set morGt := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b i, j, false))), i))
            with hvv
  set F' := fun (b : Fin d → μ) (j : ℕ) => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, submoduleInProof_29 i' ^ Γ i else CoeffWeightedHomogeneousComponent i ^ a'
        with hF'
  have hGrpOverIdentity_7 : ∀ i, CoeffWeightedHomogeneousComponent i = ∑ j, α' i j • grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
      (rename (fun s => inlInProof_7 (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) :=
      fun i => by
    have h1 := congrArg (fun F => grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K
      (rename (fun s => inlInProof_7 (μ := μ) i (Sum.inl (e s))) F))
          (hEqCoeff mon hmonImpl hsurj (formHkill_3 i))
    simp only [map_sum, map_smul] at h1
    exact h1
  have hSubmoduleIdentity_34 : ∀ b i, ℓ b i - (tt b i * CoeffWeightedHomogeneousComponent i + submoduleInProof_29 i * morGt b i) ∈ subringInProof_13 := fun b i => by
    rw [hGrpOverIdentity_7 i]
    simp only [hℓ, hvv]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
    exact Submodule.smul_mem _ _ (grpOverGtInr den num e u a E mon m k' hk1Impl i (b i) j)
  have hComputableGt : ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) = d * (E + E * N) + κ + 1 := by push_cast; ring
  have hMulEqMulLeMul_4 : (0 : ℝ) ≤ d * (E + E * N) := by positivity
  have hComapIdentity : (1 : ℝ) ≤ ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by rw [hComputableGt]; linarith
  have hDiscrEqOne : g ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1
      ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by
    have h1 := prodMemDep Finset.univ (fun i => MatrixAevalIffCondition i ^ E * IsIntegralIsIntegralAlgebraMap i ^ E) (fun _ => (E + E * N : ℝ))
        fun i _ =>
      depBound_5 (le_of_eq (by ring)) (mulMemDep (powMemDep (hX1 _ i) E) (powMemDep (hSubmoduleDepIdentity_5 i) E))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact depBound_5 (by rw [hComputableGt]; linarith) h1
  have hInrMembership : ∀ (b : Fin d → μ) (i : Fin d) (flag : Bool), ∑ j, α' i j •
      grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b i, j, flag))), i)) ∈
        submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) :=
    fun b i flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (depBound_5 hComapIdentity (hX1 _ i))
  have wittVector_117 : ∀ (b : Fin d → μ) (j : Fin d), F' b (j + 1) ∈ submoduleDep p _ K 1 primeWittVector ∧
      F' b (j + 1) ∈ (Submodule.span K {(∏ i, submoduleInProof_29 i) ^ Γ j} ⊔ subringInProof_13 ⊔ Submodule.span K {F' b j}) *
        submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 primeWittVector :=
    fun b => hD p K (ArithmeticCarrier_2 α β μ × Fin d) (m + 1) subringInProof_13 g CoeffWeightedHomogeneousComponent (ℓ b) (tt b) submoduleInProof_29 (morGt b) hDiscrEqOne fun i =>
      ⟨depBound_5 (by rw [hComputableGt]; linarith) (hSubmoduleDepIdentity_6 i), hInrMembership b i true,
        depBound_5 hComapIdentity (hX1 _ i), depBound_5 hComapIdentity (hX1 _ i), hInrMembership b i false, hSubmoduleIdentity_34 b i⟩
  have hLamBound_5 : g ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K τ'
      (d * (E * t + E * (t * N))) := by
    have h1 := prodMemDep Finset.univ (fun i => MatrixAevalIffCondition i ^ E * IsIntegralIsIntegralAlgebraMap i ^ E)
      (fun _ => (E * t + E * (t * N) : ℝ)) fun i _ =>
        mulMemDep (depBound_5 (mul_le_mul_of_nonneg_left (hτ _).2 hE0) (powMemDep (hArithmeticCarrier _ i) E))
          (powMemDep (hSubmoduleDepIdentity_4 i) E)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have hMon_2 : ∀ (b : Fin d → μ) (j : ℕ), j < d →
      F' b (j + 1) ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K τ' (γ (j + 1)) := by
    intro b j hjd
    have hd1Impl : 1 ≤ d := by omega
    set Af : ℕ → ℝ := fun i => ((a' + Γ i : ℕ) : ℝ) * s + ((d - 1 : ℕ) : ℝ) *
        ((Γ i : ℝ) * τ (.inr (.inl 3)))
      with argInProof_12
    set Cc : ℝ := (a' : ℝ) * (t * κ) with hCc
    have hC0Impl : 0 ≤ Cc := by positivity
    have hfac : ∀ i : Fin d,
        (if (i : ℕ) < j + 1 then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, submoduleInProof_29 i' ^ Γ i
        else CoeffWeightedHomogeneousComponent i ^ a') ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K τ'
          (if (i : ℕ) < j + 1 then Af i else Cc) := by
      intro i
      by_cases hi : (i : ℕ) < j + 1
      · rw [ite_eq_left hi, ite_eq_left hi]
        have hSubmoduleDepIdentity_3 : ℓ b i ∈ submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K τ' s :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
              (depBound_5 (hsmImpl (b i) j) (hArithmeticCarrier _ i))
        have h1 := prodMemDep (Finset.univ.erase i) (fun i' => submoduleInProof_29 i' ^ Γ i)
          (fun _ => (Γ i : ℝ) * τ (.inr (.inl 3))) fun i' _ => powMemDep (hArithmeticCarrier _ i') (Γ i)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin,
          nsmul_eq_mul] at h1
        exact mulMemDep (powMemDep hSubmoduleDepIdentity_3 (a' + Γ i)) h1
      · rw [ite_eq_right hi, ite_eq_right hi]
        exact powMemDep (hSubmoduleDepIdentity_8 i) a'
    have hprodImpl := prodMemDep Finset.univ _ (fun i : Fin d => if (i : ℕ) < j + 1 then Af i else Cc)
      fun i _ => hfac i
    have hsum : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else Cc) ≤
        ∑ i ∈ Finset.range (j + 1), Af i + d * Cc := by
      have h1 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else Cc) ≤
          ∑ i : Fin d, ((if (i : ℕ) < j + 1 then Af i else 0) + Cc) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
      have h2 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else 0) =
          ∑ i ∈ Finset.range (j + 1), Af i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < j + 1 then Af i else 0) d,
          ← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h1
      exact h1
    have hMvPolynomialIdentity_6 : ∑ i ∈ Finset.range (j + 1), Af i = ∑ i ∈ Finset.range (j + 1),
        (((a' : ℝ) + (Γ i : ℝ)) * s + (Γ i : ℝ) * ((d : ℝ) - 1) * τ (.inr (.inl 3))) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [argInProof_12]
        push_cast [Nat.cast_sub hd1Impl]
        ring
    have hDetIdentity_8 := hγ j hjd
    push_cast at hDetIdentity_8
    have hMvPolynomialIdentity_5 : (d : ℝ) * Cc = d * a' * t * κ := by rw [hCc]; ring
    refine depBound_5 ?_ (mulMemDep hLamBound_5 hprodImpl)
    linarith [hsum, hMvPolynomialIdentity_6, hDetIdentity_8, hMvPolynomialIdentity_5]
  have binaryPolynomialLam : ∀ (b : Fin d → μ) (j : ℕ), j ≤ d →
      F' b j ∈ (Z (j + 1) ⊔ subringInProof_13) * submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1
        (d * (k + (E * N + κ * a' + k) + E)) ∧ (1 ≤ j → F' b j ∈ Z (j + 1)) := by
    intro b j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun h => absurd h (by norm_num)⟩
      have e0 : F' b 0 = ∏ i, MatrixAevalIffCondition i ^ E * (IsIntegralIsIntegralAlgebraMap i ^ E * CoeffWeightedHomogeneousComponent i ^ a') := by
        simp only [hF', hg, Nat.not_lt_zero, ↓reduceIte]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by ring
      rw [e0]
      exact hInrNonneg_2
    | succ j ih =>
      intro hj
      have hjd : j < d := hj
      have ih1 := (ih hjd.le).1
      obtain ⟨hdegImpl, hspanImpl⟩ := wittVector_117 b ⟨j, hjd⟩
      have hle : (Submodule.span K {(∏ i, submoduleInProof_29 i) ^ Γ j} ⊔ subringInProof_13 ⊔ Submodule.span K {F' b j}) *
            submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 primeWittVector ≤
          (Submodule.span K {(∏ i, submoduleInProof_29 i) ^ Γ j} ⊔ subringInProof_13 ⊔ Z (j + 1)) *
            submoduleDep p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K 1 k' := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        refine sup_le (sup_le ?_ ?_) ?_
        · exact mul_le_mul' (le_sup_left.trans le_sup_left) (depBound_5 hAddBound_22)
        · exact mul_le_mul' (le_sup_right.trans le_sup_left) (depBound_5 hAddBound_22)
        · exact (submoduleBound_10 ih1).trans
            (mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                (depBound_5 hA3))
      have hmem : F' b (j + 1) ∈ Z (j + 1 + 1) := by
        refine xMemArithmetic (j := j + 1) (depBound_5 hAddBound_22 hdegImpl) (hMon_2 b j hjd) ?_
        intro f
        cases f
        rw [hUs j]
        exact hle hspanImpl
      exact ⟨xMemDep_2 hs₀ (Submodule.mem_sup_left hmem), fun _ => hmem⟩
  have hPowerSeriesIdentity_6 : ∀ l, ev K (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) x
      (grpOver p (fun _ : ArithmeticCarrier_2 α β μ × Fin d => m + 1) K (X l)) = (x l).coeff 0 ^ p ^ m :=
      fun l => by
    rw [grpOverEqAeval, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  rcases Nat.eq_zero_or_pos d with hd0Impl | hd1Impl
  · subst hd0Impl
    exfalso
    have h1 := hx' 1 (xMemArithmetic (j := 0) (depMembership_2 (Nat.cast_nonneg _))
      (depMembership_2 (by simpa using hValueNonneg_24)) fun f => by
        cases f
        rw [hU0Impl, Finset.univ_eq_empty, Finset.prod_empty]
        have h2 : (1 : idealMvPowerSeries K _) ∈ (Submodule.span K {1} ⊔ ⊥ ⊔ subringInProof_13) * submoduleDep p _ K 1 (k' : ℝ) :=
          xMemSubmodule_2 ⊥ subringInProof_13 (depMembership_2 (Nat.cast_nonneg _))
        rw [sup_bot_eq] at h2
        exact xMemDep le_sup_left le_rfl h2)
    rw [map_one] at h1
    exact one_ne_zero h1
  by_contra hcon
  push Not at hcon
  have hnz : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧
      (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have h := hcon i
    have hdetImpl : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := K))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i))).symm
    rw [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ← hdetImpl]
      at h
    simp only [ne_eq, mul_eq_zero, not_or] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hα0 : ∀ i, (fun j => α' i j) ≠ 0 := by
    intro i h0
    apply hMatrixIdentity_20 i
    rw [hEqCoeff mon hmonImpl hsurj (formHkill_3 i)]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show (form i).coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have mulLeAdd : ∀ i, ∃ b,
      ∑ j, α' i j * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m ≠ 0 := by
    intro i
    by_contra hallImpl
    push Not at hallImpl
    have hMatrixIdentity_13 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => α' i j, hα0 i, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← hallImpl b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have isIntegralInProof_184 := RingHom.map_det (iterateFrobenius K p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0)
    have h1 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, isIntegralInProof_184]
      exact hMatrixIdentity_13
    exact (hnz i).2.2.2 ((pow_eq_zero_iff hp0).1 h1)
  choose b hb using mulLeAdd
  have logHeightLeFinrank := hx' _ ((binaryPolynomialLam b d le_rfl).2 hd1Impl)
  have iooCarrier : F' b d = g * ∏ i : Fin d,
      (ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, submoduleInProof_29 i' ^ Γ i) := by
    simp only [hF']
    exact congrArg (g * ·) (Finset.prod_congr rfl fun i _ => ite_eq_left i.isLt)
  rw [iooCarrier, hg, map_mul, map_prod, map_prod] at logHeightLeFinrank
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_) logHeightLeFinrank
  · rw [map_mul, map_pow, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
    · simp only [hBaseMembership]
      rw [hPowerSeriesIdentity_6]
      exact pow_ne_zero _ (hnz i).1
    · simp only [renameInl_12]
      rw [grpOverEqAeval, eval_rename]
      have h2 := pow_ne_zero (p ^ m) (hnz i).2.1
      rw [evalIdentity_54] at h2
      exact h2
  · rw [map_mul, map_pow, map_prod]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun i' _ => ?_)
    · simp only [hℓ]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, hPowerSeriesIdentity_6]
      exact hb i
    · rw [map_pow]
      refine pow_ne_zero _ ?_
      simp only [hsizeInProof_2]
      rw [hPowerSeriesIdentity_6]
      exact pow_ne_zero _ (hnz i').2.2.1

end Arithmetic.V.EffectiveForm.ModelProximityRelations

namespace Arithmetic.V.GrowthSteps
open Arithmetic.V.EffectiveForm.ModelProximityRelations

theorem HeightResidueShortCoversData.hkArithmeticAddBound : IntermediateFieldSubmoduleMatrixData PrimeDenCondition := fun _ _ _ h =>
  hkArithmetic (addBound_197 h) (addBound_139 h)

end Arithmetic.V.GrowthSteps
