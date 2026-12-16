import P.DiophantineApplications.PlaneOcticHeights.ExpInjWithZero
import P.DiophantineApplications.PlaneOcticHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

namespace generatorsCondition_2

variable {k : Type} [Field k]

theorem ncardEqN [CharZero k] [IsAlgClosed k] {n : ℕ} (hn : 0 < n) {a : k} (ha : a ≠ 0) :
    {z : k | z ^ n = a}.ncard = n := by
  classical
  have hsetImpl : {z : k | z ^ n = a} = ↑(Polynomial.nthRoots n a).toFinset := by
    ext z; simp [Polynomial.mem_nthRoots hn]
  rw [hsetImpl, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup]
  · rw [Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]
  · exact Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C a (by exact_mod_cast hn.ne') ha)

theorem conjIdentityEqY {R : Type} (y : Fin 4 → R) (j : Fin 3) :
    (y ∘ pairSwap j) ∘ pairSwap j = y := by
  funext i; simp [pairSwap]

def uniformCondition (p : Fin 3 × k × k) : Set (Fin 4 → k) := {x | IsOnPairedLine p.2.1 p.2.2 (x ∘ pairSwap p.1)}

def conjIdentity_25 (p : Fin 3 × k × k × k) : Set (Fin 4 → k) :=
  {x | IsOnQuadricPair p.2.1 p.2.2.1 p.2.2.2 (x ∘ pairSwap p.1)}

theorem evalIdentityEqUniformCondition (N : ℕ) : fermatLines k N =
    uniformCondition '' (Set.univ ×ˢ ({z : k | z ^ N = -1} ×ˢ {z : k | z ^ N = -1})) := by
  ext C
  simp only [fermatLines, uniformCondition, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨j, ζ, η, hζ, hη, rfl⟩; exact ⟨j, ζ, η, ⟨hζ, hη⟩, rfl⟩
  · rintro ⟨j, ζ, η, ⟨hζ, hη⟩, rfl⟩; exact ⟨j, ζ, η, hζ, hη, rfl⟩

theorem conjIdentityIdentity_15 : octicExtraCurves k =
    conjIdentity_25 '' (Set.univ ×ˢ ({z : k | z ^ 2 = -2} ×ˢ ({z : k | z ^ 8 = 4} ×ˢ
      {z : k | z ^ 8 = 4}))) := by
  ext C
  simp only [octicExtraCurves, conjIdentity_25, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨j, δ, β, γ, hδ, hβ, hγ, rfl⟩; exact ⟨j, δ, β, γ, ⟨hδ, hβ, hγ⟩, rfl⟩
  · rintro ⟨j, δ, β, γ, ⟨hδ, hβ, hγ⟩, rfl⟩; exact ⟨j, δ, β, γ, hδ, hβ, hγ, rfl⟩

theorem injOnUniformCondition {N : ℕ} (hN : 0 < N) :
    Set.InjOn (uniformCondition (k := k)) (Set.univ ×ˢ ({z : k | z ^ N = -1} ×ˢ {z : k | z ^ N = -1})) := by
  rintro ⟨j, ζ, η⟩ ⟨-, hζ, hη⟩ ⟨j', ζ', η'⟩ ⟨-, hζ', existsCongr⟩ h
  simp only [Set.mem_ofPred_eq] at hζ hη hζ' existsCongr
  have hValueNonneg_2 : ζ ≠ 0 := by rintro rfl; simp [zero_pow hN.ne'] at hζ
  have isAlgebraicInProof_2 : (![ζ, 1, 0, 0] ∘ pairSwap j) ∈ uniformCondition (j', ζ', η') := by
    rw [← h]; show IsOnPairedLine ζ η ((![ζ, 1, 0, 0] ∘ pairSwap j) ∘ pairSwap j)
    rw [conjIdentityEqY]; simp [IsOnPairedLine]
  have hBotIdentity : (![0, 0, η, 1] ∘ pairSwap j) ∈ uniformCondition (j', ζ', η') := by
    rw [← h]; show IsOnPairedLine ζ η ((![0, 0, η, 1] ∘ pairSwap j) ∘ pairSwap j)
    rw [conjIdentityEqY]; simp [IsOnPairedLine]
  have hj : j = j' := by
    have hA := isAlgebraicInProof_2.1
    fin_cases j <;> fin_cases j' <;> simp [pairSwap, Equiv.swap_apply_def] at hA ⊢ <;> exact hValueNonneg_2 hA
  subst hj
  have hA := isAlgebraicInProof_2.1
  have hB := hBotIdentity.2
  simp only [conjIdentityEqY] at hA hB
  simp at hA hB
  simp [hA, hB]

theorem powIdentity_803 [CharZero k] {δ β γ : k} (hδ : δ ^ 2 = -2) (hβ : β ^ 8 = 4) (hγ : γ ^ 8 = 4)
    {y : Fin 4 → k} (hy : IsOnQuadricPair δ β γ y) (h0 : y 0 = 0) :
    y 2 ^ 8 = y 3 ^ 8 ∧ y 1 ^ 8 = -2 * y 3 ^ 8 := by
  obtain ⟨e1, e2⟩ := hy
  simp only [smul_eq_mul, h0] at e1 e2
  have h2 : δ * y 2 ^ 2 = -(β ^ 2 * y 3 ^ 2) := by linear_combination e2
  have h1 : γ ^ 2 * y 1 ^ 2 = -(δ * β * (y 2 * y 3)) := by linear_combination -e1
  have hLe_104 : δ ^ 4 = 4 := by linear_combination (δ ^ 2 - 2) * hδ
  have f1 : γ ^ 8 * y 1 ^ 8 = δ ^ 4 * β ^ 4 * y 2 ^ 4 * y 3 ^ 4 := by
    have := congrArg (· ^ 4) h1; linear_combination this
  have f2 : δ ^ 2 * y 2 ^ 4 = β ^ 4 * y 3 ^ 4 := by
    have := congrArg (· ^ 2) h2; linear_combination this
  have f3Impl : δ ^ 4 * y 2 ^ 8 = β ^ 8 * y 3 ^ 8 := by
    have := congrArg (· ^ 4) h2; linear_combination this
  have g1 : 4 * y 1 ^ 8 = 4 * (β ^ 4 * y 2 ^ 4 * y 3 ^ 4) := by
    linear_combination f1 - y 1 ^ 8 * hγ + β ^ 4 * y 2 ^ 4 * y 3 ^ 4 * hLe_104
  have g2 : β ^ 4 * y 2 ^ 4 = -2 * y 3 ^ 4 := by
    linear_combination (-1 / 2 : k) * (β ^ 4 * f2 - β ^ 4 * y 2 ^ 4 * hδ + y 3 ^ 4 * hβ)
  constructor
  · linear_combination (1 / 4 : k) * (f3Impl - y 2 ^ 8 * hLe_104 + y 3 ^ 8 * hβ)
  · linear_combination (1 / 4 : k) * g1 + y 3 ^ 4 * g2

theorem injOnConjIdentity [CharZero k] [IsAlgClosed k] :
    Set.InjOn (conjIdentity_25 (k := k)) (Set.univ ×ˢ ({z : k | z ^ 2 = -2} ×ˢ ({z : k | z ^ 8 = 4} ×ˢ
      {z : k | z ^ 8 = 4}))) := by
  rintro ⟨j, δ, β, γ⟩ ⟨-, hδ, hβ, hγ⟩ ⟨j', δ', β', γ'⟩ ⟨-, hLe_2, hβ', hγ'⟩ h
  simp only [Set.mem_ofPred_eq] at hδ hβ hγ hLe_2 hβ' hγ'
  have hValueNonneg : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have filterInProof_54 : β ≠ 0 := by rintro rfl; norm_num at hβ
  have hValueNonneg_24 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have hComputable_7 : δ' ≠ 0 := by rintro rfl; norm_num at hLe_2
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-β ^ 2 / δ) two_pos
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(δ * β * r) / γ ^ 2) two_pos
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (γ ^ 2 / δ) two_pos
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (δ * γ * t / β ^ 2) two_pos
  have a2 : δ * r ^ 2 + β ^ 2 = 0 := by rw [hr]; field_simp; ring
  have a1 : -(γ ^ 2 * s ^ 2) = δ * β * r := by rw [hs]; field_simp
  have b1Impl : δ * t ^ 2 - γ ^ 2 = 0 := by rw [ht]; field_simp; ring
  have b2Impl : β ^ 2 * u ^ 2 = δ * γ * t := by rw [hu]; field_simp
  have hByIdentity_726 : IsOnQuadricPair δ β γ ![0, s, r, 1] := by
    constructor
    · simp; linear_combination a1
    · simp; linear_combination a2
  have hAddBoundIdentity_2 : IsOnQuadricPair δ β γ ![t, 1, 0, u] := by
    constructor
    · simp; linear_combination b1Impl
    · simp; linear_combination b2Impl
  have hBaseIdentity_7 : r ^ 8 = 1 := by
    have := (powIdentity_803 hδ hβ hγ hByIdentity_726 rfl).1; simpa using this
  have hPowEqInvAnti_2 : s ^ 8 = -2 := by
    have := (powIdentity_803 hδ hβ hγ hByIdentity_726 rfl).2; simpa using this
  have mem : ∀ y : Fin 4 → k, IsOnQuadricPair δ β γ y → y ∘ pairSwap j ∈ conjIdentity_25 (j', δ', β', γ') := by
    intro y hy
    rw [← h]; show IsOnQuadricPair δ β γ ((y ∘ pairSwap j) ∘ pairSwap j)
    rwa [conjIdentityEqY]
  have hj : j = j' := by
    have hA := powIdentity_803 hLe_2 hβ' hγ' (mem _ hByIdentity_726) (by fin_cases j <;> rfl)
    fin_cases j <;> fin_cases j' <;> simp [pairSwap, Equiv.swap_apply_def, hBaseIdentity_7, hPowEqInvAnti_2] at hA ⊢ <;>
      norm_num at hA
  subst hj
  have isAlgebraicInProof_2 := mem _ hByIdentity_726
  have hBotIdentity := mem _ hAddBoundIdentity_2
  simp only [conjIdentity_25, Set.mem_ofPred_eq, conjIdentityEqY] at isAlgebraicInProof_2 hBotIdentity
  obtain ⟨hSumLeSumIdentity, a2'⟩ := isAlgebraicInProof_2
  obtain ⟨hLocBoundIdentity, hZModIdentity_8⟩ := hBotIdentity
  simp at hSumLeSumIdentity a2' hLocBoundIdentity hZModIdentity_8
  have hr0 : r ≠ 0 := by rintro rfl; apply filterInProof_54; simpa using a2
  have ht0Impl : t ≠ 0 := by rintro rfl; apply hValueNonneg_24; simpa using b1Impl
  have bbImpl : β ^ 2 * δ' = β' ^ 2 * δ := by linear_combination δ' * a2 - δ * a2'
  have gg : γ ^ 2 * δ' = γ' ^ 2 * δ := by linear_combination -δ' * b1Impl + δ * hLocBoundIdentity
  have hdd : (δ' - δ) * (δ' + δ) = 0 := by linear_combination hLe_2 - hδ
  rcases mul_eq_zero.1 hdd with hd | hd
  · have hd : δ' = δ := by linear_combination hd
    subst hd
    have hAddEqMatrixIdentity : β' ^ 2 = β ^ 2 := mul_right_cancel₀ hComputable_7 (by linear_combination -bbImpl)
    have gg' : γ' ^ 2 = γ ^ 2 := mul_right_cancel₀ hComputable_7 (by linear_combination -gg)
    have e1 : δ' * r * (β - β') = 0 := by linear_combination -a1 + hSumLeSumIdentity + s ^ 2 * gg'
    have e2 : δ' * t * (γ - γ') = 0 := by linear_combination -b2Impl + hZModIdentity_8 - u ^ 2 * hAddEqMatrixIdentity
    simp only [mul_eq_zero, hComputable_7, hr0, ht0Impl, false_or, sub_eq_zero] at e1 e2
    rw [e1, e2]
  · have hd : δ' = -δ := by linear_combination hd
    subst hd
    have hAddEqMatrixIdentity : β' ^ 2 = -β ^ 2 := mul_right_cancel₀ hValueNonneg (by linear_combination -bbImpl)
    have gg' : γ' ^ 2 = -γ ^ 2 := mul_right_cancel₀ hValueNonneg (by linear_combination -gg)
    have e1 : δ * r * (β - β') = 0 := by linear_combination -a1 - hSumLeSumIdentity - s ^ 2 * gg'
    simp only [mul_eq_zero, hValueNonneg, hr0, false_or, sub_eq_zero] at e1
    subst e1
    exact absurd (by linear_combination (1 / 2 : k) * hAddEqMatrixIdentity : β ^ 2 = 0) (pow_ne_zero 2 filterInProof_54)

theorem disjointEvalIdentity [CharZero k] : Disjoint (fermatLines k 8) (octicExtraCurves k) := by
  rw [Set.disjoint_left]
  rintro C ⟨j, ζ, η, hζ, hη, rfl⟩ ⟨j', δ, β, γ, hδ, hβ, hγ, hC⟩
  have hValueNonneg_2 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  have hValueNonneg : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have hValueNonneg_24 : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have isAlgebraicInProof_2 : (![ζ, 1, 0, 0] ∘ pairSwap j) ∈ {x : Fin 4 → k | IsOnQuadricPair δ β γ (x ∘ pairSwap j')} := by
    rw [← hC]; show IsOnPairedLine ζ η ((![ζ, 1, 0, 0] ∘ pairSwap j) ∘ pairSwap j)
    rw [conjIdentityEqY]; simp [IsOnPairedLine]
  obtain ⟨e1, e2⟩ := isAlgebraicInProof_2
  fin_cases j <;> fin_cases j' <;> simp [pairSwap, Equiv.swap_apply_def] at e1 e2 <;>
    simp_all

end generatorsCondition_2

open generatorsCondition_2 in
theorem generatorsCondition_2 : FermatCurveCounts := by
  intro k _ _ _
  refine ⟨fun N hN => ?_, ?_, disjointEvalIdentity⟩
  · rw [evalIdentityEqUniformCondition, (injOnUniformCondition hN).ncard_image, Set.ncard_prod, Set.ncard_prod,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      ncardEqN hN (neg_ne_zero.2 one_ne_zero)]
    ring
  · rw [conjIdentityIdentity_15, injOnConjIdentity.ncard_image, Set.ncard_prod, Set.ncard_prod,
      Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      ncardEqN two_pos (by norm_num), ncardEqN (by norm_num) (by norm_num)]
    norm_num

end Arithmetic.PlaneOctic
