import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace arithmeticLevelSeven_5

theorem aLeC {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  le_of_pow_le_pow_left₀ two_ne_zero zero_le h

theorem mulLeM_2 {x y M : Γ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : x * y ≤ M := by
  refine aLeC ?_
  calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := mul_pow x y 2
    _ ≤ M * M := mul_le_mul' hx hy
    _ = M ^ 2 := (sq M).symm

theorem mulLeM_6 {c x y M : Γ} (hx : c * x ^ 2 ≤ M) (hy : c * y ^ 2 ≤ M) :
    c * x * y ≤ M := by
  refine aLeC ?_
  calc (c * x * y) ^ 2 = (c * x ^ 2) * (c * y ^ 2) := by simp only [sq]; ac_rfl
    _ ≤ M * M := mul_le_mul' hx hy
    _ = M ^ 2 := (sq M).symm

theorem mulLeM_8 {c x M : Γ} (hc : c ≤ 1) (hx : x ≤ M) : c * x ≤ M :=
  (mul_le_of_le_one_left' hc).trans hx

variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}

theorem addLeMax_46 (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (g h : F) :
    w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
  simpa only [Nat.cast_ofNat] using hδ.add g h

theorem mulBoundInProof_491 (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (g h : F) :
    w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  simpa only [Nat.cast_ofNat] using hδ.mul g h

theorem powBoundInProof_1411 (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (g : F) :
    w (δ (g ^ 2) - g * δ g - g * δ g) ≤ w 2 * w g ^ 2 := by
  simpa only [sq] using mulBoundInProof_491 hδ g g

theorem subLeMul_12 (hδ : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 2 - 2) ≤ w 2 * w 2 := by
  simpa only [Nat.cast_ofNat] using hδ.prime

def matrixIdentity_10 (δ : F → F) (t g a b r : F) : F :=
  δ g - 2 * a * δ a - 2 * t * b * δ b - b ^ 2 * δ t - 2 * δ r - 2 * r

def val (δ : F → F) (t g a b r : F) : F := a ^ 2 * t * b ^ 2 + (matrixIdentity_10 δ t g a b r / 2) ^ 2

theorem matrixIdentityLeMul_5 (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) {t g a b r : F} {M : Γ}
    (ha : w a ^ 2 ≤ M) (hb : w t * w b ^ 2 ≤ M) (hr : w r ≤ M)
    (hg : g = a ^ 2 + t * b ^ 2 + 2 * r) : w (matrixIdentity_10 δ t g a b r) ≤ w 2 * M := by
  subst hg
  have h21 : w 2 ≤ 1 := h2.le
  have ha' : w (a ^ 2) ≤ M := by rwa [map_pow]
  have hb' : w (t * b ^ 2) ≤ M := by rwa [map_mul, map_pow]
  have hs : w (a ^ 2 + t * b ^ 2) ≤ M := Valuation.map_add_le w ha' hb'
  have hAddNeZero : w (2 * r) ≤ M := by rw [map_mul]; exact mulLeM_8 h21 hr
  have e : matrixIdentity_10 δ t (a ^ 2 + t * b ^ 2 + 2 * r) a b r =
      (δ (a ^ 2 + t * b ^ 2 + 2 * r) - δ (a ^ 2 + t * b ^ 2) - δ (2 * r)) +
      (δ (a ^ 2 + t * b ^ 2) - δ (a ^ 2) - δ (t * b ^ 2)) +
      (δ (a ^ 2) - a * δ a - a * δ a) + (δ (t * b ^ 2) - t * δ (b ^ 2) - b ^ 2 * δ t) +
      t * (δ (b ^ 2) - b * δ b - b * δ b) + (δ (2 * r) - 2 * δ r - r * δ 2) +
      r * (δ 2 - 2) := by
    unfold matrixIdentity_10; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_)
    ?_) ?_
  · exact (addLeMax_46 hδ _ _).trans (by gcongr; exact max_le hs hAddNeZero)
  · exact (addLeMax_46 hδ _ _).trans (by gcongr; exact max_le ha' hb')
  · exact (powBoundInProof_1411 hδ a).trans (by gcongr)
  · exact (mulBoundInProof_491 hδ t (b ^ 2)).trans (by rw [map_pow]; gcongr)
  · rw [map_mul]
    calc w t * w (δ (b ^ 2) - b * δ b - b * δ b) ≤ w t * (w 2 * w b ^ 2) := by
          gcongr; exact powBoundInProof_1411 hδ b
      _ = w 2 * (w t * w b ^ 2) := mul_left_comm _ _ _
      _ ≤ w 2 * M := by gcongr
  · exact (mulBoundInProof_491 hδ 2 r).trans (by gcongr; exact mulLeM_8 h21 hr)
  · rw [map_mul]
    calc w r * w (δ 2 - 2) ≤ M * (w 2 * w 2) := mul_le_mul' hr (subLeMul_12 hδ)
      _ = w 2 * (w 2 * M) := by rw [mul_comm M, mul_assoc]
      _ ≤ w 2 * M := by gcongr; exact mulLeM_8 h21 le_rfl

theorem computablePredGtPrime_3 (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0) {t : F} (ht : MaxCondition_4 w t) (g : F) :
    ∃ a b r : F, g = a ^ 2 + t * b ^ 2 + 2 * r ∧ w a ^ 2 ≤ w g ∧ w t * w b ^ 2 ≤ w g ∧
      w r ≤ w g := by
  obtain ⟨a, b, h⟩ := ht.2.2 g
  have hp : 0 < w 2 := (Valuation.pos_iff w).2 memComplSingletonIff
  have hab : w (a ^ 2 + t * b ^ 2) ≤ w g := by
    have : a ^ 2 + t * b ^ 2 = g - (g - a ^ 2 - t * b ^ 2) := by ring
    rw [this]
    exact Valuation.map_sub_le w le_rfl (h.trans (mulLeM_8 h2.le le_rfl))
  rw [ht.2.1] at hab
  refine ⟨a, b, (g - a ^ 2 - t * b ^ 2) / 2, by field_simp; ring, le_of_max_le_left hab,
    le_of_max_le_right hab, ?_⟩
  rw [map_div₀, div_le_iff₀ hp, mul_comm (w g)]
  exact h

theorem maxLeM {x y M : Γ} (hx : x ^ 2 ≤ M) (hy : y ^ 2 ≤ M) : max x y ^ 2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem maxLeM_4 {c x y M : Γ} (hx : c * x ^ 2 ≤ M) (hy : c * y ^ 2 ≤ M) :
    c * max x y ^ 2 ≤ M := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem prodGt {c E : F} {X M : Γ} (h : w E ≤ w 2 * X) (hc : w c * X ≤ M) :
    w (c * E) ≤ w 2 * M := by
  rw [map_mul]
  calc w c * w E ≤ w c * (w 2 * X) := by gcongr
    _ = w 2 * (w c * X) := mul_left_comm _ _ _
    _ ≤ w 2 * M := by gcongr

theorem powBoundInProof_1726 (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0) {t : F} (ht : MaxCondition_4 w t) {a' b' r x y s : F}
    {M : Γ} (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M)
    (hr' : w (r + s + a' * x + t * b' * y) ≤ M) (hxy : x ^ 2 + t * y ^ 2 = 2 * s) :
    w x ^ 2 ≤ w 2 * M ∧ w t * w y ^ 2 ≤ w 2 * M ∧ w s ≤ M := by
  have hp : 0 < w 2 := (Valuation.pos_iff w).2 memComplSingletonIff
  have hN2 : max (w x ^ 2) (w t * w y ^ 2) = w 2 * w s := by
    rw [← ht.2.1, hxy, map_mul]
  have hscImpl : w s ≤ max M (max (w a' * w x) (w t * w b' * w y)) := by
    have : s = (r + s + a' * x + t * b' * y) - r - a' * x - t * b' * y := by ring
    rw [this]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w ?_ ?_) ?_) ?_
    · exact hr'.trans (le_max_left _ _)
    · exact hr.trans (le_max_left _ _)
    · rw [map_mul]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [map_mul, map_mul]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hc2Impl : max (w a' * w x) (w t * w b' * w y) ^ 2 ≤ M * (w 2 * w s) := by
    rw [← hN2]
    rcases le_total (w a' * w x) (w t * w b' * w y) with h | h
    · rw [max_eq_right h]
      calc (w t * w b' * w y) ^ 2 = (w t * w b' ^ 2) * (w t * w y ^ 2) := by
            simp only [sq]; ac_rfl
        _ ≤ M * _ := mul_le_mul' hb' (le_max_right _ _)
    · rw [max_eq_left h]
      calc (w a' * w x) ^ 2 = w a' ^ 2 * w x ^ 2 := mul_pow _ _ _
        _ ≤ M * _ := mul_le_mul' ha' (le_max_left _ _)
  have hNM : w 2 * w s ≤ w 2 * M := by
    set c := max (w a' * w x) (w t * w b' * w y)
    rcases le_total c M with h | h
    · gcongr; exact hscImpl.trans (max_le le_rfl h)
    · have hs' : w s ≤ c := hscImpl.trans (max_le h le_rfl)
      have key : c * c ≤ c * (w 2 * M) := by
        calc c * c = c ^ 2 := (sq c).symm
          _ ≤ M * (w 2 * w s) := hc2Impl
          _ ≤ M * (w 2 * c) := by gcongr
          _ = c * (w 2 * M) := by ac_rfl
      rcases (zero_le (a := c)).eq_or_lt with h0 | h0
      · calc w 2 * w s ≤ w 2 * c := by gcongr
          _ = 0 := by rw [← h0, mul_zero]
          _ ≤ _ := zero_le
      · have hc : c ≤ w 2 * M := le_of_mul_le_mul_left key h0
        calc w 2 * w s ≤ w 2 * c := by gcongr
          _ ≤ w 2 * (w 2 * M) := by gcongr
          _ ≤ w 2 * M := by gcongr; exact mulLeM_8 h2.le le_rfl
  refine ⟨(le_max_left _ _).trans (hN2 ▸ hNM), (le_max_right _ _).trans (hN2 ▸ hNM),
    le_of_mul_le_mul_left hNM hp⟩

theorem isUnitDet (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) {t g a' b' r x y s : F} {M : Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M)
    (hx : w x ^ 2 ≤ w 2 * M) (hy : w t * w y ^ 2 ≤ w 2 * M) (hs : w s ≤ M)
    (hxy : x ^ 2 + t * y ^ 2 = 2 * s) :
    w (matrixIdentity_10 δ t g (a' + x) (b' + y) r - matrixIdentity_10 δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y)) ≤ w 2 * (w 2 * M) := by
  have h21 : w 2 ≤ 1 := h2.le
  have hM : w 2 * M ≤ M := mulLeM_8 h21 le_rfl
  have hAevalEqRange : w x ^ 2 ≤ M := hx.trans hM
  have toExtInProof_19 : w t * w y ^ 2 ≤ M := hy.trans hM
  have hax : w a' * w x ≤ M := mulLeM_2 ha' hAevalEqRange
  have hby : w t * w b' * w y ≤ M := mulLeM_6 hb' toExtInProof_19
  have hm : max (w a') (w x) ^ 2 ≤ M := maxLeM ha' hAevalEqRange
  have hm' : w t * max (w b') (w y) ^ 2 ≤ M := maxLeM_4 hb' toExtInProof_19
  have hPowEqMul_9 : δ (x ^ 2 + t * y ^ 2) = δ (2 * s) := congrArg δ hxy
  have e : matrixIdentity_10 δ t g (a' + x) (b' + y) r - matrixIdentity_10 δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y) =
      (δ (x ^ 2) - x * δ x - x * δ x) + t * (δ (y ^ 2) - y * δ y - y * δ y) +
      (δ (t * y ^ 2) - t * δ (y ^ 2) - y ^ 2 * δ t) +
      (δ (x ^ 2 + t * y ^ 2) - δ (x ^ 2) - δ (t * y ^ 2)) + (-s) * (δ 2 - 2) +
      (-1) * (δ (2 * s) - 2 * δ s - s * δ 2) +
      (-(2 * (a' + x))) * (δ (a' + x) - δ a' - δ x) +
      (-(2 * t * (b' + y))) * (δ (b' + y) - δ b' - δ y) +
      2 * (δ (r + s + a' * x + t * b' * y) - δ (r + s + a' * x) - δ (t * b' * y)) +
      2 * (δ (r + s + a' * x) - δ (r + s) - δ (a' * x)) + 2 * (δ (r + s) - δ r - δ s) +
      2 * (δ (a' * x) - a' * δ x - x * δ a') +
      2 * (δ (t * b' * y) - t * b' * δ y - y * δ (t * b')) +
      (2 * y) * (δ (t * b') - t * δ b' - b' * δ t) := by
    unfold matrixIdentity_10; linear_combination (-1 : F) * hPowEqMul_9
  rw [e]
  have hrs : w (r + s) ≤ M := Valuation.map_add_le w hr hs
  have haxImpl : w (a' * x) ≤ M := by rwa [map_mul]
  have hAddEqValuation_11 : w (r + s + a' * x) ≤ M := Valuation.map_add_le w hrs haxImpl
  have hMemUnionIdentity : w (t * b' * y) ≤ M := by rwa [map_mul, map_mul]
  have hw2Impl : ∀ {X : Γ}, X ≤ M → w 2 * X ≤ w 2 * M := fun h => by gcongr
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact (powBoundInProof_1411 hδ x).trans (by gcongr)
  · exact prodGt (powBoundInProof_1411 hδ y) hy
  · exact (mulBoundInProof_491 hδ t (y ^ 2)).trans (by rw [map_pow]; gcongr)
  · exact (addLeMax_46 hδ _ _).trans (by
      gcongr; exact max_le (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
  · refine prodGt (subLeMul_12 hδ) ?_
    rw [Valuation.map_neg, mul_comm]; gcongr
  · refine prodGt (mulBoundInProof_491 hδ 2 s) ?_
    rw [Valuation.map_neg, Valuation.map_one, one_mul]; gcongr
  · refine prodGt (addLeMax_46 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact mulLeM_2 ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine prodGt (addLeMax_46 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine mulLeM_6 ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · exact prodGt (addLeMax_46 hδ _ _) (hw2Impl (max_le hAddEqValuation_11 hMemUnionIdentity))
  · exact prodGt (addLeMax_46 hδ _ _) (hw2Impl (max_le hrs haxImpl))
  · exact prodGt (addLeMax_46 hδ _ _) (hw2Impl (max_le hr hs))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (hw2Impl hax)
  · refine prodGt (mulBoundInProof_491 hδ _ _) (hw2Impl ?_)
    rwa [map_mul]
  · refine prodGt (mulBoundInProof_491 hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w y * (w t * w b') = w t * w b' * w y := mul_comm _ _
      _ ≤ M := hby

section sizes
variable {X Y M c : Γ}

theorem k1Impl (hX : X ≤ M) (hY : Y ≤ M) : c * X * Y ≤ c * M ^ 2 := by
  rw [sq, ← mul_assoc]; gcongr

theorem k2Impl (hX : X ≤ M) (hY : Y ≤ c * M) : X * Y ≤ c * M ^ 2 :=
  (mul_le_mul' hX hY).trans_eq (by rw [sq]; ac_rfl)

theorem k3 (hX : X ≤ c * M) (hY : Y ≤ M) : X * Y ≤ c * M ^ 2 := by
  rw [mul_comm]; exact k2Impl hY hX

theorem k4 (hc : c ≤ 1) (hX : X ≤ M) (hY : Y ≤ c * M) : c * X * Y ≤ c * M ^ 2 :=
  k1Impl hX (hY.trans (mulLeM_8 hc le_rfl))

theorem k5 (hc : c ≤ 1) (hX : X ≤ c * M) (hY : Y ≤ c * M) : X * Y ≤ c * M ^ 2 :=
  k2Impl (hX.trans (mulLeM_8 hc le_rfl)) hY

end sizes

theorem addLeTop (memComplSingletonIff : (2 : F) ≠ 0) {z : F} {M : Γ} (h : w z ≤ w 2 * M) : w (z / 2) ≤ M := by
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 memComplSingletonIff), mul_comm]; exact h

theorem toPIdentity (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0) {t : F} (ht : MaxCondition_4 w t)
    {g a b r a' b' r' : F} {M : Γ}
    (ha' : w a' ^ 2 ≤ M) (hb' : w t * w b' ^ 2 ≤ M) (hr : w r ≤ M) (hr' : w r' ≤ M)
    (hg : g = a ^ 2 + t * b ^ 2 + 2 * r) (hg' : g = a' ^ 2 + t * b' ^ 2 + 2 * r') :
    w (val δ t g a b r - val δ t g a' b' r') ≤ w 2 * M ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨x, rfl⟩ : ∃ x, a = a' + x := ⟨a - a', by ring⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = b' + y := ⟨b - b', by ring⟩
  obtain ⟨s, rfl⟩ : ∃ s, r' = r + s + a' * x + t * b' * y := ⟨r' - r - a' * x - t * b' * y, by ring⟩
  have hxy : x ^ 2 + t * y ^ 2 = 2 * s := by linear_combination hg' - hg
  obtain ⟨hx, hy, hs⟩ := powBoundInProof_1726 h2 memComplSingletonIff ht ha' hb' hr hr' hxy
  have hε0 := isUnitDet hδ h2 (g := g) ha' hb' hr hx hy hs hxy
  have hD0 := matrixIdentityLeMul_5 hδ h2 ha' hb' hr' hg'
  have hM : w 2 * M ≤ M := mulLeM_8 h21 le_rfl
  have hAevalEqRange : w x ^ 2 ≤ M := hx.trans hM
  have toExtInProof_19 : w t * w y ^ 2 ≤ M := hy.trans hM
  have hax : w a' * w x ≤ M := mulLeM_2 ha' hAevalEqRange
  have hby : w t * w b' * w y ≤ M := mulLeM_6 hb' toExtInProof_19
  have hu : w (a' * x + t * b' * y) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, hKerSubschemeIsoIdentity⟩ : ∃ ε, matrixIdentity_10 δ t g (a' + x) (b' + y) r =
      matrixIdentity_10 δ t g a' b' (r + s + a' * x + t * b' * y) + 2 * (a' * x + t * b' * y) + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * M := by
    refine addLeTop memComplSingletonIff ?_
    have : matrixIdentity_10 δ t g (a' + x) (b' + y) r - matrixIdentity_10 δ t g a' b' (r + s + a' * x + t * b' * y)
      - 2 * (a' * x + t * b' * y) = ε := by rw [hKerSubschemeIsoIdentity]; ring
    rwa [this] at hε0
  rw [hKerSubschemeIsoIdentity]
  generalize matrixIdentity_10 δ t g a' b' (r + s + a' * x + t * b' * y) = D at hD0 ⊢
  have hD : w (D / 2) ≤ M := addLeTop memComplSingletonIff hD0
  have key : w (2 * (D / 2) * (a' * x + t * b' * y) + 2 * (D / 2) * (ε / 2) + a' ^ 2 * x ^ 2 +
      2 * (a' * x) * (t * b' * y) + (t * b' ^ 2) * (t * y ^ 2) +
      2 * (a' * x + t * b' * y) * (ε / 2) + (ε / 2) ^ 2 +
      2 * a' ^ 2 * (t * b' * y) + 2 * (a' * x) * (t * b' ^ 2) + 2 * (a' * x) * (t * b' * y) +
      a' ^ 2 * (t * y ^ 2) + x ^ 2 * (t * b' ^ 2) + x ^ 2 * (t * y ^ 2) +
      2 * (a' * x) * (t * b' * y) + 2 * (a' * x) * (t * y ^ 2) + 2 * (t * b' * y) * x ^ 2)
      ≤ w 2 * M ^ 2 := by
    have hb2 : w t * w b' ^ 2 ≤ M := hb'
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact k1Impl hD hu
    · rw [map_mul, map_mul]; exact k4 h21 hD hε
    · simp only [map_mul, map_pow]; exact k2Impl ha' hx
    · simp only [map_mul]; exact k1Impl hax hby
    · simp only [map_mul, map_pow]; exact k2Impl hb2 hy
    · rw [map_mul, map_mul]; exact k4 h21 hu hε
    · rw [map_pow, sq]; exact k5 h21 hε hε
    · simp only [map_mul, map_pow]; exact k1Impl ha' hby
    · simp only [map_mul, map_pow]; exact k1Impl hax hb2
    · simp only [map_mul]; exact k1Impl hax hby
    · simp only [map_mul, map_pow]; exact k2Impl ha' hy
    · simp only [map_mul, map_pow]; exact k3 hx hb2
    · simp only [map_mul, map_pow]; exact k5 h21 (hx.trans le_rfl) hy
    · simp only [map_mul]; exact k1Impl hax hby
    · simp only [map_mul, map_pow]; exact k4 h21 hax hy
    · simp only [map_mul, map_pow]; exact k4 h21 hby hx
  convert key using 2
  field_simp
  ring

theorem addLeMul_38 (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (x : F) : w (δ (-x) + δ x) ≤ w 2 * w x := by
  have h0 : δ 0 = 0 := by
    have := mulBoundInProof_491 hδ 0 0
    simp only [map_zero, mul_zero, zero_mul, sub_zero] at this
    simpa using this
  have := addLeMax_46 hδ x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  rw [← Valuation.map_neg]; convert this using 2; ring

theorem ad (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) {t g h a1 b1Impl r1 a2 b2Impl r2 : F} {M : Γ}
    (ha1Impl : w a1 ^ 2 ≤ M) (hb1 : w t * w b1Impl ^ 2 ≤ M) (hr1 : w r1 ≤ M)
    (ha2Impl : w a2 ^ 2 ≤ M) (hb2 : w t * w b2Impl ^ 2 ≤ M) (hr2Impl : w r2 ≤ M) :
    w (matrixIdentity_10 δ t (g + h) (a1 + a2) (b1Impl + b2Impl) (r1 + r2 + -(a1 * a2 + t * b1Impl * b2Impl)) -
      (δ (g + h) - δ g - δ h) - matrixIdentity_10 δ t g a1 b1Impl r1 - matrixIdentity_10 δ t h a2 b2Impl r2 -
      2 * (a1 * a2 + t * b1Impl * b2Impl)) ≤ w 2 * (w 2 * M) := by
  have h21 : w 2 ≤ 1 := h2.le
  have hm : max (w a1) (w a2) ^ 2 ≤ M := maxLeM ha1Impl ha2Impl
  have hm' : w t * max (w b1Impl) (w b2Impl) ^ 2 ≤ M := maxLeM_4 hb1 hb2
  have haaImpl : w a1 * w a2 ≤ M := mulLeM_2 ha1Impl ha2Impl
  have hbbImpl : w t * w b1Impl * w b2Impl ≤ M := mulLeM_6 hb1 hb2
  have hLeRflIdentity_4 : w (a1 * a2) ≤ M := by rwa [map_mul]
  have hbb' : w (t * b1Impl * b2Impl) ≤ M := by rwa [map_mul, map_mul]
  have hp : w (a1 * a2 + t * b1Impl * b2Impl) ≤ M := Valuation.map_add_le w hLeRflIdentity_4 hbb'
  have hrrImpl : w (r1 + r2) ≤ M := Valuation.map_add_le w hr1 hr2Impl
  have hw2Impl : ∀ {X : Γ}, X ≤ M → w 2 * X ≤ w 2 * M := fun h => by gcongr
  have e : matrixIdentity_10 δ t (g + h) (a1 + a2) (b1Impl + b2Impl) (r1 + r2 + -(a1 * a2 + t * b1Impl * b2Impl)) -
      (δ (g + h) - δ g - δ h) - matrixIdentity_10 δ t g a1 b1Impl r1 - matrixIdentity_10 δ t h a2 b2Impl r2 -
      2 * (a1 * a2 + t * b1Impl * b2Impl) =
      (-(2 * (a1 + a2))) * (δ (a1 + a2) - δ a1 - δ a2) +
      (-(2 * t * (b1Impl + b2Impl))) * (δ (b1Impl + b2Impl) - δ b1Impl - δ b2Impl) +
      (-2) * (δ (r1 + r2) - δ r1 - δ r2) + 2 * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) +
      (2 * b2Impl) * (δ (t * b1Impl) - t * δ b1Impl - b1Impl * δ t) +
      2 * (δ (t * b1Impl * b2Impl) - t * b1Impl * δ b2Impl - b2Impl * δ (t * b1Impl)) +
      2 * (δ (a1 * a2 + t * b1Impl * b2Impl) - δ (a1 * a2) - δ (t * b1Impl * b2Impl)) +
      (-2) * (δ (-(a1 * a2 + t * b1Impl * b2Impl)) + δ (a1 * a2 + t * b1Impl * b2Impl)) +
      (-2) * (δ (r1 + r2 + -(a1 * a2 + t * b1Impl * b2Impl)) - δ (r1 + r2) -
        δ (-(a1 * a2 + t * b1Impl * b2Impl))) := by
    unfold matrixIdentity_10; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · refine prodGt (addLeMax_46 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, mul_assoc]; gcongr
    exact mulLeM_2 ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans hm) hm
  · refine prodGt (addLeMax_46 hδ _ _) ?_
    rw [Valuation.map_neg, map_mul, map_mul, mul_assoc, mul_assoc]; gcongr
    rw [← mul_assoc]
    refine mulLeM_6 ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (Valuation.map_add w _ _) 2)).trans hm') hm'
  · refine prodGt (addLeMax_46 hδ _ _) ?_
    rw [Valuation.map_neg]; exact hw2Impl (max_le hr1 hr2Impl)
  · exact prodGt (mulBoundInProof_491 hδ _ _) (hw2Impl haaImpl)
  · refine prodGt (mulBoundInProof_491 hδ _ _) ?_
    rw [map_mul, mul_assoc]; gcongr
    calc w b2Impl * (w t * w b1Impl) = w t * w b1Impl * w b2Impl := mul_comm _ _
      _ ≤ M := hbbImpl
  · refine prodGt (mulBoundInProof_491 hδ _ _) (hw2Impl ?_)
    rwa [map_mul]
  · exact prodGt (addLeMax_46 hδ _ _) (hw2Impl (max_le hLeRflIdentity_4 hbb'))
  · refine prodGt (addLeMul_38 hδ _) ?_
    rw [Valuation.map_neg]; exact hw2Impl hp
  · refine prodGt (addLeMax_46 hδ _ _) ?_
    rw [Valuation.map_neg]; exact hw2Impl (max_le hrrImpl (by rwa [Valuation.map_neg]))

theorem addValuationWithTop_3 (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0) {t g h a1 b1Impl r1 a2 b2Impl r2 : F}
    {M : Γ} (ha1Impl : w a1 ^ 2 ≤ M) (hb1 : w t * w b1Impl ^ 2 ≤ M) (hr1 : w r1 ≤ M)
    (ha2Impl : w a2 ^ 2 ≤ M) (hb2 : w t * w b2Impl ^ 2 ≤ M) (hr2Impl : w r2 ≤ M)
    (hg : g = a1 ^ 2 + t * b1Impl ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * b2Impl ^ 2 + 2 * r2) :
    w (val δ t (g + h) (a1 + a2) (b1Impl + b2Impl) (r1 + r2 + -(a1 * a2 + t * b1Impl * b2Impl)) -
      val δ t g a1 b1Impl r1 - val δ t h a2 b2Impl r2 - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
      w 2 * M ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  have hE := ad (g := g) (h := h) hδ h2 ha1Impl hb1 hr1 ha2Impl hb2 hr2Impl
  have hD1 := matrixIdentityLeMul_5 hδ h2 ha1Impl hb1 hr1 hg
  have hD2Impl := matrixIdentityLeMul_5 hδ h2 ha2Impl hb2 hr2Impl hh
  have hdec : ∀ {a b r : F}, w a ^ 2 ≤ M → w t * w b ^ 2 ≤ M → w r ≤ M →
      w (a ^ 2 + t * b ^ 2 + 2 * r) ≤ M := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact mulLeM_8 h21 hr)
  have hZImpl : w (δ (g + h) - δ g - δ h) ≤ w 2 * M := (addLeMax_46 hδ g h).trans (by
    gcongr; exact max_le (hg ▸ hdec ha1Impl hb1 hr1) (hh ▸ hdec ha2Impl hb2 hr2Impl))
  have haaImpl : w a1 * w a2 ≤ M := mulLeM_2 ha1Impl ha2Impl
  have hbbImpl : w t * w b1Impl * w b2Impl ≤ M := mulLeM_6 hb1 hb2
  have hp : w (a1 * a2 + t * b1Impl * b2Impl) ≤ M :=
    Valuation.map_add_le w (by rwa [map_mul]) (by rwa [map_mul, map_mul])
  unfold val
  obtain ⟨ε, hKerSubschemeIsoIdentity⟩ : ∃ ε, matrixIdentity_10 δ t (g + h) (a1 + a2) (b1Impl + b2Impl) (r1 + r2 + -(a1 * a2 + t * b1Impl * b2Impl)) =
      (δ (g + h) - δ g - δ h) + matrixIdentity_10 δ t g a1 b1Impl r1 + matrixIdentity_10 δ t h a2 b2Impl r2 +
      2 * (a1 * a2 + t * b1Impl * b2Impl) + ε := ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * M := by
    refine addLeTop memComplSingletonIff ?_
    have : matrixIdentity_10 δ t (g + h) (a1 + a2) (b1Impl + b2Impl) (r1 + r2 + -(a1 * a2 + t * b1Impl * b2Impl)) -
      (δ (g + h) - δ g - δ h) - matrixIdentity_10 δ t g a1 b1Impl r1 - matrixIdentity_10 δ t h a2 b2Impl r2 -
      2 * (a1 * a2 + t * b1Impl * b2Impl) = ε := by rw [hKerSubschemeIsoIdentity]; ring
    rwa [this] at hE
  rw [hKerSubschemeIsoIdentity]
  generalize matrixIdentity_10 δ t g a1 b1Impl r1 = D1 at hD1 ⊢
  generalize matrixIdentity_10 δ t h a2 b2Impl r2 = D2 at hD2Impl ⊢
  generalize δ (g + h) - δ g - δ h = Z at hZImpl ⊢
  subst hg hh
  have hα := addLeTop memComplSingletonIff hZImpl
  have he1 := addLeTop memComplSingletonIff hD1
  have he2Impl := addLeTop memComplSingletonIff hD2Impl
  have key : w (2 * (Z / 2) * (D1 / 2) + 2 * (Z / 2) * (D2 / 2) +
      2 * (Z / 2) * (a1 * a2 + t * b1Impl * b2Impl) + 2 * (Z / 2) * (ε / 2) + 2 * (D1 / 2) * (D2 / 2) +
      2 * (D1 / 2) * (a1 * a2 + t * b1Impl * b2Impl) + 2 * (D1 / 2) * (ε / 2) +
      2 * (D2 / 2) * (a1 * a2 + t * b1Impl * b2Impl) + 2 * (D2 / 2) * (ε / 2) +
      2 * (a1 * a2 + t * b1Impl * b2Impl) * (ε / 2) + (ε / 2) ^ 2 +
      2 * a1 ^ 2 * (t * b1Impl * b2Impl) + 2 * a2 ^ 2 * (t * b1Impl * b2Impl) + 2 * (a1 * a2) * (t * b1Impl ^ 2) +
      2 * (a1 * a2) * (t * b2Impl ^ 2) + 2 * (a1 * a2) * (t * b1Impl * b2Impl) +
      2 * (a1 * a2) * (t * b1Impl * b2Impl) + 2 * (a1 * a2) * (t * b1Impl * b2Impl) +
      2 * (-r2) * a1 ^ 2 + 2 * (-r2) * (t * b1Impl ^ 2) + 2 * (-r1) * a2 ^ 2 +
      2 * (-r1) * (t * b2Impl ^ 2) + 2 * (-(2 * r1)) * r2) ≤ w 2 * M ^ 2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact k1Impl hα he1
    · rw [map_mul, map_mul]; exact k1Impl hα he2Impl
    · rw [map_mul, map_mul]; exact k1Impl hα hp
    · rw [map_mul, map_mul]; exact k4 h21 hα hε
    · rw [map_mul, map_mul]; exact k1Impl he1 he2Impl
    · rw [map_mul, map_mul]; exact k1Impl he1 hp
    · rw [map_mul, map_mul]; exact k4 h21 he1 hε
    · rw [map_mul, map_mul]; exact k1Impl he2Impl hp
    · rw [map_mul, map_mul]; exact k4 h21 he2Impl hε
    · rw [map_mul, map_mul]; exact k4 h21 hp hε
    · rw [map_pow, sq]; exact k5 h21 hε hε
    · simp only [map_mul, map_pow]; exact k1Impl ha1Impl hbbImpl
    · simp only [map_mul, map_pow]; exact k1Impl ha2Impl hbbImpl
    · simp only [map_mul, map_pow]; exact k1Impl haaImpl hb1
    · simp only [map_mul, map_pow]; exact k1Impl haaImpl hb2
    · simp only [map_mul]; exact k1Impl haaImpl hbbImpl
    · simp only [map_mul]; exact k1Impl haaImpl hbbImpl
    · simp only [map_mul]; exact k1Impl haaImpl hbbImpl
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact k1Impl hr2Impl ha1Impl
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact k1Impl hr2Impl hb1
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact k1Impl hr1 ha2Impl
    · simp only [map_mul, map_pow, Valuation.map_neg]; exact k1Impl hr1 hb2
    · simp only [map_mul, Valuation.map_neg]; exact k1Impl (mulLeM_8 h21 hr1) hr2Impl
  convert key using 2
  field_simp
  ring

theorem powBoundInProof_1510 {t a1 b1Impl r1 a2 b2Impl r2 : F} {M1Impl M2 : Γ}
    (ha1Impl : w a1 ^ 2 ≤ M1Impl) (hb1 : w t * w b1Impl ^ 2 ≤ M1Impl) (hr1 : w r1 ≤ M1Impl)
    (ha2Impl : w a2 ^ 2 ≤ M2) (hb2 : w t * w b2Impl ^ 2 ≤ M2) (hr2Impl : w r2 ≤ M2) :
    w (a1 * a2) ^ 2 ≤ M1Impl * M2 ∧ w (t * b1Impl * b2Impl) ^ 2 ≤ M1Impl * M2 ∧
    w (a1 * a2 + t * b1Impl * b2Impl) ^ 2 ≤ M1Impl * M2 ∧ w t * w (a1 * b2Impl) ^ 2 ≤ M1Impl * M2 ∧
    w t * w (a2 * b1Impl) ^ 2 ≤ M1Impl * M2 ∧ w t * w (a1 * b2Impl + a2 * b1Impl) ^ 2 ≤ M1Impl * M2 ∧
    w (a1 ^ 2 + t * b1Impl ^ 2) ≤ M1Impl ∧ w (a2 ^ 2 + t * b2Impl ^ 2) ≤ M2 ∧
    w (a1 * a2 * (t * b1Impl * b2Impl)) ≤ M1Impl * M2 ∧
    w (r1 * (a2 ^ 2 + t * b2Impl ^ 2) + r2 * (a1 ^ 2 + t * b1Impl ^ 2) + (r1 * r2 + r1 * r2) +
      -(a1 * a2 * (t * b1Impl * b2Impl) + a1 * a2 * (t * b1Impl * b2Impl))) ≤ M1Impl * M2 := by
  have hu2 : w (a1 * a2) ^ 2 ≤ M1Impl * M2 := by rw [map_mul, mul_pow]; exact mul_le_mul' ha1Impl ha2Impl
  have hv2Impl : w (t * b1Impl * b2Impl) ^ 2 ≤ M1Impl * M2 := by
    rw [map_mul, map_mul]
    calc (w t * w b1Impl * w b2Impl) ^ 2 = (w t * w b1Impl ^ 2) * (w t * w b2Impl ^ 2) := by
          simp only [sq]; ac_rfl
      _ ≤ M1Impl * M2 := mul_le_mul' hb1 hb2
  have hm2Impl : w t * w (a1 * b2Impl) ^ 2 ≤ M1Impl * M2 := by
    rw [map_mul, mul_pow]
    calc w t * (w a1 ^ 2 * w b2Impl ^ 2) = w a1 ^ 2 * (w t * w b2Impl ^ 2) := mul_left_comm _ _ _
      _ ≤ M1Impl * M2 := mul_le_mul' ha1Impl hb2
  have hn2 : w t * w (a2 * b1Impl) ^ 2 ≤ M1Impl * M2 := by
    rw [map_mul, mul_pow, mul_comm M1Impl]
    calc w t * (w a2 ^ 2 * w b1Impl ^ 2) = w a2 ^ 2 * (w t * w b1Impl ^ 2) := mul_left_comm _ _ _
      _ ≤ M2 * M1Impl := mul_le_mul' ha2Impl hb1
  have hS : ∀ {a b : F} {N : Γ}, w a ^ 2 ≤ N → w t * w b ^ 2 ≤ N → w (a ^ 2 + t * b ^ 2) ≤ N :=
    fun ha hb => Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow])
  have hY : w (a1 * a2 * (t * b1Impl * b2Impl)) ≤ M1Impl * M2 := by rw [map_mul]; exact mulLeM_2 hu2 hv2Impl
  have hrrImpl : w (r1 * r2) ≤ M1Impl * M2 := by rw [map_mul]; exact mul_le_mul' hr1 hr2Impl
  refine ⟨hu2, hv2Impl, (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans
    (maxLeM hu2 hv2Impl), hm2Impl, hn2, (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
    (Valuation.map_add w _ _) 2)).trans (maxLeM_4 hm2Impl hn2), hS ha1Impl hb1, hS ha2Impl hb2, hY, ?_⟩
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_)
    (Valuation.map_add_le w hrrImpl hrrImpl)) ?_
  · rw [map_mul]; exact mul_le_mul' hr1 (hS ha2Impl hb2)
  · rw [map_mul, mul_comm M1Impl]; exact mul_le_mul' hr2Impl (hS ha1Impl hb1)
  · rw [Valuation.map_neg]; exact Valuation.map_add_le w hY hY

theorem expLeS {A B M : Γ} (e : A = w 2 * B) (h : B ≤ M) : A ≤ w 2 * M := by
  rw [e]; gcongr

theorem minpolyIdentity (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) {t g h a1 b1Impl r1 a2 b2Impl r2 : F} {M1Impl M2 : Γ}
    (ha1Impl : w a1 ^ 2 ≤ M1Impl) (hb1 : w t * w b1Impl ^ 2 ≤ M1Impl) (hr1 : w r1 ≤ M1Impl)
    (ha2Impl : w a2 ^ 2 ≤ M2) (hb2 : w t * w b2Impl ^ 2 ≤ M2) (hr2Impl : w r2 ≤ M2)
    (hg : g = a1 ^ 2 + t * b1Impl ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * b2Impl ^ 2 + 2 * r2) :
    w (matrixIdentity_10 δ t (g * h) (a1 * a2 + t * b1Impl * b2Impl) (a1 * b2Impl + a2 * b1Impl)
      (r1 * (a2 ^ 2 + t * b2Impl ^ 2) + r2 * (a1 ^ 2 + t * b1Impl ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * b1Impl * b2Impl) + a1 * a2 * (t * b1Impl * b2Impl))) -
      (δ (g * h) - g * δ h - h * δ g) - g * matrixIdentity_10 δ t h a2 b2Impl r2 - h * matrixIdentity_10 δ t g a1 b1Impl r1) ≤
      w 2 * (w 2 * (M1Impl * M2)) := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨hu2, hv2Impl, ha3Impl, hm2Impl, hn2, coeffInProof_53, hS1, hS2, hY, -⟩ := powBoundInProof_1510 ha1Impl hb1 hr1 ha2Impl hb2 hr2Impl
  have huv : w (a1 * a2) * w (t * b1Impl * b2Impl) ≤ M1Impl * M2 := mulLeM_2 hu2 hv2Impl
  have hrrImpl : w (r1 * r2) ≤ M1Impl * M2 := by rw [map_mul]; exact mul_le_mul' hr1 hr2Impl
  have hX1 : w (r1 * (a2 ^ 2 + t * b2Impl ^ 2)) ≤ M1Impl * M2 := by
    rw [map_mul]; exact mul_le_mul' hr1 hS2
  have hX2 : w (r2 * (a1 ^ 2 + t * b1Impl ^ 2)) ≤ M1Impl * M2 := by
    rw [map_mul, mul_comm M1Impl]; exact mul_le_mul' hr2Impl hS1
  have varsX : w (r1 * r2 + r1 * r2) ≤ M1Impl * M2 := Valuation.map_add_le w hrrImpl hrrImpl
  have ecInProof_3 : w (a1 * a2 * (t * b1Impl * b2Impl) + a1 * a2 * (t * b1Impl * b2Impl)) ≤ M1Impl * M2 :=
    Valuation.map_add_le w hY hY
  have hValuationIdentity_27 := Valuation.map_add_le w hX1 hX2
  have hValuationIdentity_132 := Valuation.map_add_le w hValuationIdentity_27 varsX
  have hMulLeMulLeftIdentity : w (-(a1 * a2 * (t * b1Impl * b2Impl) + a1 * a2 * (t * b1Impl * b2Impl))) ≤ M1Impl * M2 := by
    rwa [Valuation.map_neg]
  have hw2Impl : ∀ {X : Γ}, X ≤ M1Impl * M2 → w 2 * X ≤ w 2 * (M1Impl * M2) := fun h => by gcongr
  have hMulEqMapMul_10 : w (t * b1Impl) * w b2Impl = w (t * b1Impl * b2Impl) := (map_mul w _ _).symm
  have e : matrixIdentity_10 δ t (g * h) (a1 * a2 + t * b1Impl * b2Impl) (a1 * b2Impl + a2 * b1Impl)
      (r1 * (a2 ^ 2 + t * b2Impl ^ 2) + r2 * (a1 ^ 2 + t * b1Impl ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * b1Impl * b2Impl) + a1 * a2 * (t * b1Impl * b2Impl))) -
      (δ (g * h) - g * δ h - h * δ g) - g * matrixIdentity_10 δ t h a2 b2Impl r2 - h * matrixIdentity_10 δ t g a1 b1Impl r1 =
      2 * (2 * (r1 * r2)) + 2 * (2 * (a1 * a2 * (t * b1Impl * b2Impl))) +
      (-(2 * (a1 * a2 + t * b1Impl * b2Impl))) *
        (δ (a1 * a2 + t * b1Impl * b2Impl) - δ (a1 * a2) - δ (t * b1Impl * b2Impl)) +
      (-(2 * (a1 * a2 + t * b1Impl * b2Impl))) * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) +
      (-(2 * (a1 * a2 + t * b1Impl * b2Impl))) * (δ (t * b1Impl * b2Impl) - t * b1Impl * δ b2Impl - b2Impl * δ (t * b1Impl)) +
      (-(2 * (a1 * a2 + t * b1Impl * b2Impl) * b2Impl)) * (δ (t * b1Impl) - t * δ b1Impl - b1Impl * δ t) +
      (-(2 * t * (a1 * b2Impl + a2 * b1Impl))) * (δ (a1 * b2Impl + a2 * b1Impl) - δ (a1 * b2Impl) - δ (a2 * b1Impl)) +
      (-(2 * t * (a1 * b2Impl + a2 * b1Impl))) * (δ (a1 * b2Impl) - a1 * δ b2Impl - b2Impl * δ a1) +
      (-(2 * t * (a1 * b2Impl + a2 * b1Impl))) * (δ (a2 * b1Impl) - a2 * δ b1Impl - b1Impl * δ a2) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * b2Impl ^ 2) + r2 * (a1 ^ 2 + t * b1Impl ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * b1Impl * b2Impl) + a1 * a2 * (t * b1Impl * b2Impl))) -
        δ (r1 * (a2 ^ 2 + t * b2Impl ^ 2) + r2 * (a1 ^ 2 + t * b1Impl ^ 2) + (r1 * r2 + r1 * r2)) -
        δ (-(a1 * a2 * (t * b1Impl * b2Impl) + a1 * a2 * (t * b1Impl * b2Impl)))) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * b2Impl ^ 2) + r2 * (a1 ^ 2 + t * b1Impl ^ 2) + (r1 * r2 + r1 * r2)) -
        δ (r1 * (a2 ^ 2 + t * b2Impl ^ 2) + r2 * (a1 ^ 2 + t * b1Impl ^ 2)) - δ (r1 * r2 + r1 * r2)) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * b2Impl ^ 2) + r2 * (a1 ^ 2 + t * b1Impl ^ 2)) -
        δ (r1 * (a2 ^ 2 + t * b2Impl ^ 2)) - δ (r2 * (a1 ^ 2 + t * b1Impl ^ 2))) +
      (-2) * (δ (r1 * (a2 ^ 2 + t * b2Impl ^ 2)) - r1 * δ (a2 ^ 2 + t * b2Impl ^ 2) -
        (a2 ^ 2 + t * b2Impl ^ 2) * δ r1) +
      (-(2 * r1)) * (δ (a2 ^ 2 + t * b2Impl ^ 2) - δ (a2 ^ 2) - δ (t * b2Impl ^ 2)) +
      (-(2 * r1)) * (δ (a2 ^ 2) - a2 * δ a2 - a2 * δ a2) +
      (-(2 * r1)) * (δ (t * b2Impl ^ 2) - t * δ (b2Impl ^ 2) - b2Impl ^ 2 * δ t) +
      (-(2 * r1 * t)) * (δ (b2Impl ^ 2) - b2Impl * δ b2Impl - b2Impl * δ b2Impl) +
      (-2) * (δ (r2 * (a1 ^ 2 + t * b1Impl ^ 2)) - r2 * δ (a1 ^ 2 + t * b1Impl ^ 2) -
        (a1 ^ 2 + t * b1Impl ^ 2) * δ r2) +
      (-(2 * r2)) * (δ (a1 ^ 2 + t * b1Impl ^ 2) - δ (a1 ^ 2) - δ (t * b1Impl ^ 2)) +
      (-(2 * r2)) * (δ (a1 ^ 2) - a1 * δ a1 - a1 * δ a1) +
      (-(2 * r2)) * (δ (t * b1Impl ^ 2) - t * δ (b1Impl ^ 2) - b1Impl ^ 2 * δ t) +
      (-(2 * r2 * t)) * (δ (b1Impl ^ 2) - b1Impl * δ b1Impl - b1Impl * δ b1Impl) +
      (-2) * (δ (r1 * r2 + r1 * r2) - δ (r1 * r2) - δ (r1 * r2)) +
      (-(2 * 2)) * (δ (r1 * r2) - r1 * δ r2 - r2 * δ r1) +
      (-2) * (δ (-(a1 * a2 * (t * b1Impl * b2Impl) + a1 * a2 * (t * b1Impl * b2Impl))) +
        δ (a1 * a2 * (t * b1Impl * b2Impl) + a1 * a2 * (t * b1Impl * b2Impl))) +
      2 * (δ (a1 * a2 * (t * b1Impl * b2Impl) + a1 * a2 * (t * b1Impl * b2Impl)) - δ (a1 * a2 * (t * b1Impl * b2Impl)) -
        δ (a1 * a2 * (t * b1Impl * b2Impl))) +
      (2 * 2) * (δ (a1 * a2 * (t * b1Impl * b2Impl)) - a1 * a2 * δ (t * b1Impl * b2Impl) -
        t * b1Impl * b2Impl * δ (a1 * a2)) +
      (2 * 2 * (a1 * a2)) * (δ (t * b1Impl * b2Impl) - t * b1Impl * δ b2Impl - b2Impl * δ (t * b1Impl)) +
      (2 * 2 * (a1 * a2) * b2Impl) * (δ (t * b1Impl) - t * δ b1Impl - b1Impl * δ t) +
      (2 * 2 * (t * b1Impl * b2Impl)) * (δ (a1 * a2) - a1 * δ a2 - a2 * δ a1) := by
    subst hg hh; unfold matrixIdentity_10; ring
  rw [e]
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul]; gcongr
  · rw [map_mul, map_mul]; gcongr
  · exact prodGt (addLeMax_46 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mulLeM_2 ha3Impl (maxLeM hu2 hv2Impl)))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mulLeM_2 ha3Impl hu2))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mulLeM_2 ha3Impl hv2Impl))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mulLeM_2 ha3Impl hv2Impl))
  · exact prodGt (addLeMax_46 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mulLeM_6 coeffInProof_53 (maxLeM_4 hm2Impl hn2)))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mulLeM_6 coeffInProof_53 hm2Impl))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mulLeM_6 coeffInProof_53 hn2))
  · exact prodGt (addLeMax_46 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hValuationIdentity_132 hMulLeMulLeftIdentity))
  · exact prodGt (addLeMax_46 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hValuationIdentity_27 varsX))
  · exact prodGt (addLeMax_46 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hX1 hX2))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hS2))
  · exact prodGt (addLeMax_46 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 (max_le (by rwa [map_pow] : w (a2 ^ 2) ≤ M2) (by rwa [map_mul,
    map_pow] : w (t * b2Impl ^ 2) ≤ M2))))
  · exact prodGt (powBoundInProof_1411 hδ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 ha2Impl))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mul_le_mul' hr1 hb2))
  · exact prodGt (powBoundInProof_1411 hδ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    (mul_le_mul' hr1 hb2))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' hr2Impl hS1).trans_eq (mul_comm _ _)))
  · exact prodGt (addLeMax_46 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' hr2Impl (max_le (by rwa [map_pow] : w (a1 ^ 2) ≤ M1Impl) (by rwa [map_mul,
    map_pow] : w (t * b1Impl ^ 2) ≤ M1Impl))).trans_eq (mul_comm _ _)))
  · exact prodGt (powBoundInProof_1411 hδ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' hr2Impl ha1Impl).trans_eq (mul_comm _ _)))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ((mul_le_mul' hr2Impl hb1).trans_eq (mul_comm _ _)))
  · exact prodGt (powBoundInProof_1411 hδ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;> ac_rfl)
    ((mul_le_mul' hr2Impl hb1).trans_eq (mul_comm _ _)))
  · exact prodGt (addLeMax_46 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hrrImpl hrrImpl))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mulLeM_8 h21 (mul_le_mul' hr1 hr2Impl)))
  · exact prodGt (addLeMul_38 hδ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) ecInProof_3)
  · exact prodGt (addLeMax_46 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (max_le hY hY))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mulLeM_8 h21 huv))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mulLeM_8 h21 huv))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mulLeM_8 h21 huv))
  · exact prodGt (mulBoundInProof_491 hδ _ _) (expLeS (by simp only [Valuation.map_neg, map_mul, map_pow] <;>
    ac_rfl) (mulLeM_8 h21 huv))

theorem powBoundInProof_1670 (hδ : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0) {t g h a1 b1Impl r1 a2 b2Impl r2 : F}
    {M1Impl M2 : Γ} (ha1Impl : w a1 ^ 2 ≤ M1Impl) (hb1 : w t * w b1Impl ^ 2 ≤ M1Impl) (hr1 : w r1 ≤ M1Impl)
    (ha2Impl : w a2 ^ 2 ≤ M2) (hb2 : w t * w b2Impl ^ 2 ≤ M2) (hr2Impl : w r2 ≤ M2)
    (hg : g = a1 ^ 2 + t * b1Impl ^ 2 + 2 * r1) (hh : h = a2 ^ 2 + t * b2Impl ^ 2 + 2 * r2) :
    w (val δ t (g * h) (a1 * a2 + t * b1Impl * b2Impl) (a1 * b2Impl + a2 * b1Impl)
      (r1 * (a2 ^ 2 + t * b2Impl ^ 2) + r2 * (a1 ^ 2 + t * b1Impl ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * b1Impl * b2Impl) + a1 * a2 * (t * b1Impl * b2Impl))) -
      g ^ 2 * val δ t h a2 b2Impl r2 - h ^ 2 * val δ t g a1 b1Impl r1 -
      ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤ w 2 * (M1Impl * M2) ^ 2 := by
  have h21 : w 2 ≤ 1 := h2.le
  obtain ⟨hu2, hv2Impl, -, hm2Impl, hn2, -, hS1, hS2, hY, -⟩ := powBoundInProof_1510 ha1Impl hb1 hr1 ha2Impl hb2 hr2Impl
  have hE := minpolyIdentity (g := g) (h := h) hδ h2 ha1Impl hb1 hr1 ha2Impl hb2 hr2Impl hg hh
  have hD1 := matrixIdentityLeMul_5 hδ h2 ha1Impl hb1 hr1 hg
  have hD2Impl := matrixIdentityLeMul_5 hδ h2 ha2Impl hb2 hr2Impl hh
  have hdec : ∀ {a b r : F} {N : Γ}, w a ^ 2 ≤ N → w t * w b ^ 2 ≤ N → w r ≤ N →
      w (a ^ 2 + t * b ^ 2 + 2 * r) ≤ N := fun ha hb hr =>
    Valuation.map_add_le w (Valuation.map_add_le w (by rwa [map_pow]) (by rwa [map_mul, map_pow]))
      (by rw [map_mul]; exact mulLeM_8 h21 hr)
  have hMem_25 : w g ≤ M1Impl := hg ▸ hdec ha1Impl hb1 hr1
  have derivationInProof_133 : w h ≤ M2 := hh ▸ hdec ha2Impl hb2 hr2Impl
  have hZImpl : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (M1Impl * M2) :=
    (mulBoundInProof_491 hδ g h).trans (by gcongr)
  unfold val
  obtain ⟨ε, hKerSubschemeIsoIdentity⟩ : ∃ ε, matrixIdentity_10 δ t (g * h) (a1 * a2 + t * b1Impl * b2Impl) (a1 * b2Impl + a2 * b1Impl)
      (r1 * (a2 ^ 2 + t * b2Impl ^ 2) + r2 * (a1 ^ 2 + t * b1Impl ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * b1Impl * b2Impl) + a1 * a2 * (t * b1Impl * b2Impl))) =
      (δ (g * h) - g * δ h - h * δ g) + g * matrixIdentity_10 δ t h a2 b2Impl r2 + h * matrixIdentity_10 δ t g a1 b1Impl r1 + ε :=
    ⟨_, (add_sub_cancel _ _).symm⟩
  have hε : w (ε / 2) ≤ w 2 * (M1Impl * M2) := by
    refine addLeTop memComplSingletonIff ?_
    have : matrixIdentity_10 δ t (g * h) (a1 * a2 + t * b1Impl * b2Impl) (a1 * b2Impl + a2 * b1Impl)
      (r1 * (a2 ^ 2 + t * b2Impl ^ 2) + r2 * (a1 ^ 2 + t * b1Impl ^ 2) + (r1 * r2 + r1 * r2) +
        -(a1 * a2 * (t * b1Impl * b2Impl) + a1 * a2 * (t * b1Impl * b2Impl))) -
      (δ (g * h) - g * δ h - h * δ g) - g * matrixIdentity_10 δ t h a2 b2Impl r2 - h * matrixIdentity_10 δ t g a1 b1Impl r1 = ε := by
      rw [hKerSubschemeIsoIdentity]; ring
    rwa [this] at hE
  rw [hKerSubschemeIsoIdentity]
  generalize matrixIdentity_10 δ t g a1 b1Impl r1 = D1 at hD1 ⊢
  generalize matrixIdentity_10 δ t h a2 b2Impl r2 = D2 at hD2Impl ⊢
  generalize δ (g * h) - g * δ h - h * δ g = Z at hZImpl ⊢
  have hα := addLeTop memComplSingletonIff hZImpl
  have he1 := addLeTop memComplSingletonIff hD1
  have he2Impl := addLeTop memComplSingletonIff hD2Impl
  have hg2 : w (g * (D2 / 2)) ≤ M1Impl * M2 := by rw [map_mul]; exact mul_le_mul' hMem_25 he2Impl
  have hh1Impl : w (h * (D1 / 2)) ≤ M1Impl * M2 := by
    rw [map_mul, mul_comm M1Impl]; exact mul_le_mul' derivationInProof_133 he1
  have isMaximalInProof_12 : w (t * (a1 * b2Impl) ^ 2) ≤ M1Impl * M2 := by rwa [map_mul, map_pow]
  have hNatDegreeEqLeAntisymm : w (t * (a2 * b1Impl) ^ 2) ≤ M1Impl * M2 := by rwa [map_mul, map_pow]
  have hmn : w (t * (a1 * b2Impl) * (a2 * b1Impl)) ≤ M1Impl * M2 := by
    rw [map_mul, map_mul]; exact mulLeM_6 hm2Impl hn2
  have hMulInvIdentity : w ((a1 * a2) ^ 2) ≤ M1Impl * M2 := by rwa [map_pow]
  have hSubmoduleEqBy_7 : w ((t * b1Impl * b2Impl) ^ 2) ≤ M1Impl * M2 := by rwa [map_pow]
  have key : w (2 * (a1 * a2 * (t * b1Impl * b2Impl)) * (t * (a1 * b2Impl) ^ 2) +
      2 * (a1 * a2 * (t * b1Impl * b2Impl)) * (t * (a2 * b1Impl) ^ 2) +
      2 * (a1 * a2) ^ 2 * (t * (a1 * b2Impl) * (a2 * b1Impl)) +
      2 * (t * b1Impl * b2Impl) ^ 2 * (t * (a1 * b2Impl) * (a2 * b1Impl)) +
      2 * (-(r1 * a2 ^ 2)) * (2 * (a1 ^ 2 + t * b1Impl ^ 2) * (t * b2Impl ^ 2)) +
      2 * (-(r1 * a2 ^ 2)) * (2 * r1 * (t * b2Impl ^ 2)) +
      2 * (-(r2 * a1 ^ 2)) * (2 * (a2 ^ 2 + t * b2Impl ^ 2) * (t * b1Impl ^ 2)) +
      2 * (-(r2 * a1 ^ 2)) * (2 * r2 * (t * b1Impl ^ 2)) +
      2 * (Z / 2) * (g * (D2 / 2)) + 2 * (Z / 2) * (h * (D1 / 2)) + 2 * (Z / 2) * (ε / 2) +
      2 * (g * (D2 / 2)) * (h * (D1 / 2)) + 2 * (g * (D2 / 2)) * (ε / 2) +
      2 * (h * (D1 / 2)) * (ε / 2) + (ε / 2) ^ 2) ≤ w 2 * (M1Impl * M2) ^ 2 := by
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, map_mul]; exact k1Impl hY isMaximalInProof_12
    · rw [map_mul, map_mul]; exact k1Impl hY hNatDegreeEqLeAntisymm
    · rw [map_mul, map_mul]; exact k1Impl hMulInvIdentity hmn
    · rw [map_mul, map_mul]; exact k1Impl hSubmoduleEqBy_7 hmn
    · rw [map_mul, map_mul]
      refine k4 h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 ha2Impl) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine k4 h21 (by rw [Valuation.map_neg, map_mul, map_pow]; exact mul_le_mul' hr1 ha2Impl) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc]; gcongr
    · rw [map_mul, map_mul]
      refine k4 h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm M1Impl]; exact mul_le_mul' hr2Impl ha1Impl) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm M1Impl]; gcongr
    · rw [map_mul, map_mul]
      refine k4 h21 (by
        rw [Valuation.map_neg, map_mul, map_pow, mul_comm M1Impl]; exact mul_le_mul' hr2Impl ha1Impl) ?_
      rw [map_mul, map_mul, map_mul, map_pow, mul_assoc, mul_comm M1Impl]; gcongr
    · rw [map_mul, map_mul]; exact k1Impl hα hg2
    · rw [map_mul, map_mul]; exact k1Impl hα hh1Impl
    · rw [map_mul, map_mul]; exact k4 h21 hα hε
    · rw [map_mul, map_mul]; exact k1Impl hg2 hh1Impl
    · rw [map_mul, map_mul]; exact k4 h21 hg2 hε
    · rw [map_mul, map_mul]; exact k4 h21 hh1Impl hε
    · rw [map_pow, sq]; exact k5 h21 hε hε
  convert key using 2
  subst hg hh
  field_simp
  ring

theorem rangeEqIdeal : SubmonoidEndValuationCondition := by
  intro K F _ _ _ _ _ D u _ w δ t h2 hδ ht
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  choose A B R hdec hA hB hR using computablePredGtPrime_3 h2 memComplSingletonIff ht
  refine ⟨fun g => val δ t g (A g) (B g) (R g), { bound := ?_, add := ?_, mul := ?_ }⟩
  · intro g
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul, map_mul, map_pow, map_pow, mul_assoc, sq (w g)]
      exact mul_le_mul' (hA g) (hB g)
    · rw [map_pow]
      exact pow_le_pow_left₀ zero_le (addLeTop memComplSingletonIff (matrixIdentityLeMul_5 hδ h2 (hA g) (hB g) (hR g) (hdec g))) 2
  · intro g h
    set M := max (w g) (w h)
    have elimMono := (hA g).trans (le_max_left (w g) (w h))
    have factorialBoundIdentity := (hB g).trans (le_max_left (w g) (w h))
    have coeffIffRange := (hR g).trans (le_max_left (w g) (w h))
    have decreasingByInProof := (hA h).trans (le_max_right (w g) (w h))
    have discriminantDeriv := (hB h).trans (le_max_right (w g) (w h))
    have comapInProof_2 := (hR h).trans (le_max_right (w g) (w h))
    have hs : g + h = (A g + A h) ^ 2 + t * (B g + B h) ^ 2 +
        2 * (R g + R h + -(A g * A h + t * B g * B h)) := by
      linear_combination hdec g + hdec h
    have hr3Impl : w (R g + R h + -(A g * A h + t * B g * B h)) ≤ M := by
      refine Valuation.map_add_le w (Valuation.map_add_le w coeffIffRange comapInProof_2) ?_
      rw [Valuation.map_neg]
      exact Valuation.map_add_le w (by rw [map_mul]; exact mulLeM_2 elimMono decreasingByInProof)
        (by rw [map_mul, map_mul]; exact mulLeM_6 factorialBoundIdentity discriminantDeriv)
    have hu := toPIdentity hδ h2 memComplSingletonIff ht
      ((pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2).trans (maxLeM elimMono decreasingByInProof))
      ((mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (Valuation.map_add w _ _) 2)).trans
        (maxLeM_4 factorialBoundIdentity discriminantDeriv))
      ((hR (g + h)).trans (Valuation.map_add w g h)) hr3Impl (hdec (g + h)) hs
    have hvImpl := addValuationWithTop_3 hδ h2 memComplSingletonIff elimMono factorialBoundIdentity coeffIffRange decreasingByInProof discriminantDeriv comapInProof_2 (hdec g) (hdec h)
    have := Valuation.map_add_le w hu hvImpl
    convert this using 2
    ring
  · intro g h
    obtain ⟨-, -, ha3Impl, -, -, coeffInProof_53, -, -, -, hr3Impl⟩ := powBoundInProof_1510 (hA g) (hB g) (hR g) (hA h) (hB h) (hR h)
    have hs : g * h = (A g * A h + t * B g * B h) ^ 2 + t * (A g * B h + A h * B g) ^ 2 +
        2 * (R g * (A h ^ 2 + t * B h ^ 2) + R h * (A g ^ 2 + t * B g ^ 2) +
          (R g * R h + R g * R h) +
          -(A g * A h * (t * B g * B h) + A g * A h * (t * B g * B h))) := by
      linear_combination h * hdec g + (A g ^ 2 + t * B g ^ 2 + 2 * R g) * hdec h
    have hu := toPIdentity hδ h2 memComplSingletonIff ht ha3Impl coeffInProof_53 ((hR (g * h)).trans_eq (map_mul w g h)) hr3Impl
      (hdec (g * h)) hs
    have hvImpl := powBoundInProof_1670 hδ h2 memComplSingletonIff (hA g) (hB g) (hR g) (hA h) (hB h) (hR h) (hdec g) (hdec h)
    have := Valuation.map_add_le w hu hvImpl
    convert this using 2
    ring

end arithmeticLevelSeven_5

theorem arithmeticLevelSeven_5 : SubmonoidEndValuationCondition := by
  exact Arithmetic.LevelSeven.arithmeticLevelSeven_5.rangeEqIdeal

end Arithmetic.LevelSeven
