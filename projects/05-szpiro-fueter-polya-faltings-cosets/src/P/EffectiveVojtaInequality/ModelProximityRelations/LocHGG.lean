module
public import P.EffectiveVojtaInequality.WittTaylorExpansion.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.ModelProximityRelations
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.V.FinitePlaceCoreTheory

variable {G : ℕ → ℕ}

private theorem mulLePow_3 (hG : ValuationCondition G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem powBoundInProof_6 (hG : ValuationCondition G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (Function.monotone_iterate_of_id_le (fun b => mulLePow_3 hG b) hij b).trans (hG.1.iterate j hb)

private theorem xLePow_4 (hG : ValuationCondition G) {i j b b' x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j)
    (hb : b ≤ b') : x ≤ G^[j] b' :=
  hx.trans (powBoundInProof_6 hG hij hb)

private theorem powBoundInProof_765 (hG : ValuationCondition G) (i b : ℕ) : (G^[i] b + 2) ^ 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 _)

private theorem addLeMax (hG : ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b := by
  have hx' := xLePow_4 hG hx (le_max_left i j) le_rfl
  have hy' := xLePow_4 hG hy (le_max_right i j) le_rfl
  have := powBoundInProof_765 hG (max i j) b
  nlinarith

private theorem mulLeMax_2 (hG : ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b := by
  have hx' := xLePow_4 hG hx (le_max_left i j) le_rfl
  have hy' := xLePow_4 hG hy (le_max_right i j) le_rfl
  have := powBoundInProof_765 hG (max i j) b
  nlinarith [Nat.mul_le_mul hx' hy']

private theorem powLeMax_4 (hG : ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b := by
  have hx' := xLePow_4 hG hx (le_max_left i j) le_rfl
  have hy' := xLePow_4 hG hy (le_max_right i j) le_rfl
  rw [Function.iterate_succ_apply']
  calc x ^ y ≤ (G^[max i j] b + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (G^[max i j] b + 2) ^ (G^[max i j] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := hG.2 _

private theorem maxBound_197 (hG : ValuationCondition G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    max x y ≤ G^[max i j] b :=
  max_le (xLePow_4 hG hx (le_max_left i j) le_rfl)
    (xLePow_4 hG hy (le_max_right i j) le_rfl)

private theorem oneLePow_9 (hG : ValuationCondition G) {k : ℕ} (hk : k ≤ 6 ^ 6) (b : ℕ) : k ≤ G^[2] b := by
  have h4 : 4 ≤ G b :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b
  exact hk.trans ((hG.2 4).trans (hG.1 h4))

private theorem qMemDep {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {x y : ℝ}
    {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω x) (h : x ≤ y) : Q ∈ submoduleDep p dep K ω y := by
  rw [submoduleDep, mem_restrictSupport_iff] at hQ ⊢
  exact fun a ha => le_trans (hQ ha) h

private theorem aDivisibility {p : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z.natAbs < p) :
    ¬ (p : ℤ) ∣ z := by
  intro hd
  have hd' := Int.natAbs_dvd_natAbs.2 hd
  rw [Int.natAbs_natCast] at hd'
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hz) hd') (not_le.2 h)

theorem locHGG : PrimeSubmoduleMatrixCondition := by
  intro hom loc G G' hGG' univ γ Φ B _ _ _ s 𝓜 g hs constructionInProof
  classical
  have hG := hGG'.1
  obtain ⟨g₁, ρ, hNatAbsEqBy, hU⟩ := univ γ Φ B s 𝓜 g constructionInProof
  have hsg : s ≤ G^[0] g := by have := constructionInProof.1; simp only [Function.iterate_zero_apply]; omega
  have hBg : Fintype.card B ≤ G^[0] g := by
    have := constructionInProof.1; simp only [Function.iterate_zero_apply]; omega
  have hg₁ : g₁ ≤ G^[1] g := (Nat.le_add_right _ _).trans hNatAbsEqBy
  have hρ : ρ ≤ G^[1] g := (Nat.le_add_left _ _).trans hNatAbsEqBy
  have hE := mulLeMax_2 hG (mulLeMax_2 hG (mulLeMax_2 hG
    (oneLePow_9 hG (k := 100) (by norm_num) g) hBg) (mulLeMax_2 hG (addLeMax hG hρ
      (oneLePow_9 hG (k := 1) (by norm_num) g)) (powLeMax_4 hG hg₁ hsg)))
    (powLeMax_4 hG (mulLeMax_2 hG (mulLeMax_2 hG
      (oneLePow_9 hG (k := 2000) (by norm_num) g) hg₁)
      (powLeMax_4 hG hsg (oneLePow_9 hG (k := 3) (by norm_num) g))) hsg)
  have hc' : 100 * Fintype.card B * ((ρ + 1) * g₁ ^ s) * (2000 * g₁ * s ^ 3) ^ s < 2 ^ G^[6] g :=
    (xLePow_4 hG hE (by norm_num) le_rfl).trans_lt Nat.lt_two_pow_self
  generalize hCdef : G^[6] g = C at hc'
  have hD {b : ℕ} (hb : g ≤ b) := mulLeMax_2 hG (mulLeMax_2 hG (mulLeMax_2 hG
    (oneLePow_9 hG (k := 27) (by norm_num) b) (xLePow_4 hG hg₁ le_rfl hb))
    (powLeMax_4 hG (xLePow_4 hG hsg le_rfl hb) (oneLePow_9 hG (k := 2)
      (by norm_num) b)))
    (mulLeMax_2 hG (oneLePow_9 hG (k := 4) (by norm_num) b)
      (xLePow_4 hG hCdef.ge le_rfl hb))
  refine ⟨27 * g₁ * s ^ 2 * (4 * C), 4 * C, ?_, fun l => ?_⟩
  · have hDrestrict := addLeMax hG (hD le_rfl) (mulLeMax_2 hG
      (oneLePow_9 hG (k := 4) (by norm_num) g) hCdef.ge)
    exact (xLePow_4 hG hDrestrict (by norm_num) le_rfl).trans (hGG'.2 g)
  have hl : g ≤ g + l := Nat.le_add_right g l
  have hll : l ≤ G^[0] (g + l) := by simp only [Function.iterate_zero_apply]; omega
  have hslImpl := xLePow_4 hG hsg le_rfl hl
  have hClosureMembership := xLePow_4 hG hCdef.ge le_rfl hl
  have h1 := oneLePow_9 hG (k := 1) (by norm_num) (g + l)
  have h2 := oneLePow_9 hG (k := 2) (by norm_num) (g + l)
  have hCardIdentity_35 := mulLeMax_2 hG (oneLePow_9 hG (k := 4) (by norm_num) (g + l)) hClosureMembership
  have isUnitInProof_123 := powLeMax_4 hG h2 hll
  have hW := addLeMax hG (mulLeMax_2 hG (mulLeMax_2 hG isUnitInProof_123 hslImpl)
    (addLeMax hG hll hCardIdentity_35)) hCardIdentity_35
  have hK := maxBound_197 hG (mulLeMax_2 hG hslImpl (addLeMax hG (addLeMax hG hll hCardIdentity_35)
    h1)) (maxBound_197 hG (addLeMax hG (hD hl) (mulLeMax_2 hG
      (oneLePow_9 hG (k := 4) (by norm_num) (g + l)) hW)) (mulLeMax_2 hG h2 isUnitInProof_123))
  have hHGG_2 := addLeMax hG (addLeMax hG (addLeMax hG isUnitInProof_123 h1) hW) hK
  refine ⟨2 ^ l + 1, 2 ^ l * s * (l + 4 * C) + 4 * C,
    max (s * (l + 4 * C + 1))
      (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)),
    (xLePow_4 hG hHGG_2 (by norm_num) le_rfl).trans (hGG'.2 _), Nat.succ_pos _,
    fun A I hI p _ hp c hc => ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hp
  have hLamMembership := lt_of_le_of_lt (le_max_right _ _) hp
  have hp2 : 2 * 2 ^ l ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hk.le
  obtain ⟨𝒜, hWittVectorSubfield_2, hWittVectorSubfield, M, hM⟩ := hU I hI (WittVector p (ResidueGeometry.PrimeFieldClosure p)) c hc
  obtain ⟨Q, hAevalGtElim, hNatDegreeLeN_2, hQ⟩ :=
    loc p (WittVector p (ResidueGeometry.PrimeFieldClosure p)) 𝒜 Φ B s g₁ ρ l C M (RingHom.id _) hs hp2 hc'
  have hR : ((27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C) : ℕ) : ℝ) ≤
      ((max (s * (l + 4 * C + 1))
        (max (27 * g₁ * s ^ 2 * (4 * C) + 4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) (2 * 2 ^ l)) : ℕ) :
        ℝ) :=
    Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨Q, hAevalGtElim, qMemDep hNatDegreeLeN_2 (Nat.cast_le.2 (le_max_left _ _)), fun κ hκ => ?_⟩
  have form := hom γ Φ B s 𝓜 I hI p c hc 𝒜 g₁ ρ M hM l (2 ^ l) (27 * g₁ * s ^ 2 * (4 * C))
    (4 * (2 ^ l * s * (l + 4 * C) + 4 * C)) Q κ
  obtain ⟨hA, ⟨he, hε, hN⟩ | ⟨he, hε, hN⟩ | ⟨hε, hN⟩⟩ := hκ
  · obtain ⟨R, hInsertNotMem, hF⟩ := form (by rw [he, hε, hN, zero_mul]; exact (hQ κ.frame).1)
    exact ⟨R, qMemDep hInsertNotMem hR, hF⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 he
    have hpi : ¬ (p : ℤ) ∣ κ.e i := aDivisibility hi (lt_of_le_of_lt (hA i) hLamMembership)
    obtain ⟨R, hInsertNotMem, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.1 κ.e ⟨i, hpi⟩)
    exact ⟨R, qMemDep hInsertNotMem hR, hF⟩
  · obtain ⟨R, hInsertNotMem, hF⟩ := form (by rw [hε, hN]; exact (hQ κ.frame).2.2 κ.e)
    exact ⟨R, qMemDep hInsertNotMem hR, hF⟩

end Arithmetic.V.EffectiveForm.ModelProximityRelations
