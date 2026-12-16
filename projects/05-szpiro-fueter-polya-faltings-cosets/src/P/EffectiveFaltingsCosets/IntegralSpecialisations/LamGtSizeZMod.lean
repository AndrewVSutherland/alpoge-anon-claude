module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamBound

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition
open NumberField MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

section Values
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

theorem pointEq {x : K} (h : x ∈ z.A) : z.val x = z.φ ⟨x, h⟩ := dif_pos h

theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z (zero_mem _)]; exact map_zero z.φ

theorem addNePadicValRat {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [pointEq z (add_mem hx hy), pointEq z hx, pointEq z hy, ← map_add]; rfl

theorem algebraMapInProof_2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z (mul_mem hx hy), pointEq z hx, pointEq z hy, ← map_mul]; rfl

theorem padicValNatIdentity (k : ℕ) : z.val (k : K) = k := by
  have hk : (⟨(k : K), natCast_mem _ k⟩ : z.A) = (k : z.A) := Subtype.ext (by simp)
  rw [pointEq z (natCast_mem _ k), hk, map_natCast]

theorem valuationEqOne : z.val 1 = 1 := by simpa using padicValNatIdentity z 1

theorem algebraMapEqSum {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valueEqZero_2 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      addNePadicValRat z (h i (Finset.mem_insert_self _ _)) (sum_mem fun t ht => h t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => h t (Finset.mem_insert_of_mem ht)]

theorem prodIdentity_4 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valuationEqOne z
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      algebraMapInProof_2 z (h i (Finset.mem_insert_self _ _)) (prod_mem fun t ht => h t (Finset.mem_insert_of_mem ht)),
      ih fun t ht => h t (Finset.mem_insert_of_mem ht)]

theorem valuationEqUnder {x : K} (hx : x ∈ z.A) (k : ℕ) : z.val (x ^ k) = z.val x ^ k := by
  simpa using prodIdentity_4 z (Finset.univ : Finset (Fin k)) (fun _ => x) fun _ _ => hx

theorem castNeZeroNeEq_2 [CharZero F] (k : ℕ) (hk : 0 < k) (h : (k : K)⁻¹ ∈ z.A) : z.val ((k : K)⁻¹) = (k : F)⁻¹ := by
  have hK : (k : K) ≠ 0 := by
    intro h0
    have := congrArg z.val h0
    rw [padicValNatIdentity, valueEqZero_2] at this
    exact (Nat.cast_ne_zero.2 hk.ne') this
  have h1 := algebraMapInProof_2 z (natCast_mem _ k) h
  rw [mul_inv_cancel₀ hK, valuationEqOne, padicValNatIdentity] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

end Values

theorem mulBoundInProof_169 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {Θ ι : Type} [Fintype Θ]
    [Nonempty Θ] (f : ι → F) (a : ι → Θ → F) (L : Θ → F) (B : ℝ) (hB : 0 ≤ B) (ha : ∀ s θ, w (a s θ) ≤ B)
    (hf : ∀ s, f s = ∑ θ, a s θ * L θ) : ∃ θ, ∀ s, w (f s) ≤ B * w (L θ) := by
  obtain ⟨realInProof_3, -, hθ₀⟩ := Finset.exists_max_image Finset.univ (fun θ => w (L θ)) Finset.univ_nonempty
  refine ⟨realInProof_3, fun s => ?_⟩
  rw [hf s]
  refine CorollariesLogCotangentCondition.sumLeM w _ _ (mul_nonneg hB (apply_nonneg w _)) fun θ _ => ?_
  rw [map_mul]
  exact mul_le_mul (ha s θ) (hθ₀ θ (Finset.mem_univ _)) (apply_nonneg w _) hB

variable (S : UltrafilterTendstoTendstoCharZero) {C : Type} [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
  {N p : ℕ} (θ : S.k) (lam : Fin p × Fin S.ω.g → S.E) (y : Fin N × Fin (S.r + 1) → C)

open Classical in
theorem sizeZModMemLam (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2) : sizeZMod S θ lam y j b l ε ∈ finrankEqLogHeight S θ lam y hθ n aevalEqPolynomial := by
  simp only [finrankEqLogHeight, encodeBound, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨(j, b, l, ε), Finset.mem_univ _, rfl⟩)))))

open Classical in
theorem lamMembership_6 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    (j : Fin N) (b : Fin (S.r + 1)) (i : Fin p) (l : Fin (S.r + 1)) :
    genFinsuppMembership_3 S θ lam y hθ j b i l ∈ finrankEqLogHeight S θ lam y hθ n aevalEqPolynomial := by
  simp only [finrankEqLogHeight, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨(j, b, i, l), Finset.mem_univ _, rfl⟩)))))

open Classical in
theorem genMemLam (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    (j : Fin N) : ((n j : gen (finsuppMembership θ lam y)))⁻¹ ∈ finrankEqLogHeight S θ lam y hθ n aevalEqPolynomial := by
  simp only [finrankEqLogHeight, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))))

open Classical in
theorem framesMembership (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    (β : Fin d → gen (finsuppMembership θ lam y)) (hβ : ∀ i, β i ∈ encodeBound S θ lam y)
    (h0 : genFinsuppMembership S θ lam y aevalEqPolynomial β ≠ 0) : β ∈ frames S θ lam y aevalEqPolynomial ∧
      genFinsuppMembership S θ lam y aevalEqPolynomial β ∈ finrankEqLogHeight S θ lam y hθ n aevalEqPolynomial := by
  have hF : β ∈ frames S θ lam y aevalEqPolynomial := Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 hβ, h0⟩
  refine ⟨hF, ?_⟩
  simp only [finrankEqLogHeight, Finset.mem_union]
  exact Or.inr (Finset.mem_image.2 ⟨β, hF, rfl⟩)

theorem sizeZModEqValuationIdentity (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) {d : ℕ}
    (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    {F : Type} [Field F] (z : PointImpl (gen (finsuppMembership θ lam y)) F) (hA : ∀ t ∈ finrankEqLogHeight S θ lam y hθ n aevalEqPolynomial, t ∈ z.A)
    (hx : ∀ b, imLmEqReLm (finsuppMembership θ lam y) b ∈ z.A) (j : Fin N) (b l : Fin (S.r + 1)) (ε : Fin 2)
    (hb : z.val (valuationIdentity_4 S θ lam y j b) ≠ 0) :
    z.val (sizeZMod S θ lam y j b l ε) =
      z.val (valuationIdentity_4 S θ lam y j l) / z.val (valuationIdentity_4 S θ lam y j b) + ((ε : ℕ) : F) := by
  have locInProof_63 := hA _ (sizeZModMemLam S θ lam y hθ n aevalEqPolynomial j b l ε)
  have hplImpl := valuationIdentityMembership S θ lam y z hx j l
  have hpb := valuationIdentityMembership S θ lam y z hx j b
  have hyb : valuationIdentity_4 S θ lam y j b ≠ 0 := fun h0 => hb (by rw [h0, valueEqZero_2])
  have hq : sizeZMod S θ lam y j b l ε - ((ε : ℕ) : gen (finsuppMembership θ lam y)) ∈ z.A := sub_mem locInProof_63 (natCast_mem _ _)
  have hK : (sizeZMod S θ lam y j b l ε - ((ε : ℕ) : gen (finsuppMembership θ lam y))) * valuationIdentity_4 S θ lam y j b =
      valuationIdentity_4 S θ lam y j l := by
    simp [sizeZMod, div_mul_cancel₀ _ hyb]
  have h1 := algebraMapInProof_2 z hq hpb
  rw [hK] at h1
  have h2 : z.val (sizeZMod S θ lam y j b l ε) =
      z.val (sizeZMod S θ lam y j b l ε - ((ε : ℕ) : gen (finsuppMembership θ lam y))) + ((ε : ℕ) : F) := by
    rw [← padicValNatIdentity z (K := gen (finsuppMembership θ lam y)) (ε : ℕ), ← addNePadicValRat z hq (natCast_mem _ _), sub_add_cancel]
  rw [h2, h1, mul_div_cancel_right₀ _ hb]

open Classical in
theorem lamGtSizeZMod_2 (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (w : Derivation S.E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ S.ω.AevalCondition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value b (o j) (fun l => y (j, l)) D = n j • w D i)
    (j₀ : Fin N) {d : ℕ}
    (aevalEqPolynomial : Basis (Fin d) (gen (finsuppMembership θ lam y)) (Derivation ℚ (gen (finsuppMembership θ lam y)) (gen (finsuppMembership θ lam y))))
    (J : Fin d → Fin p) {F : Type} [Field F] [CharZero F] (z : PointImpl (gen (finsuppMembership θ lam y)) F)
    (hA : ∀ t ∈ finrankEqLogHeight S θ lam y hθ n aevalEqPolynomial, t ∈ z.A) (j : Fin N) (b : Fin (S.r + 1))
    (hb : z.val (valuationIdentity_4 S θ lam y j b) ≠ 0) (ε : Fin (S.r + 1) → Fin 2) (hε0 : ∀ l ∈ S.ω.Λ b, ε l = 0)
    (hε : ∀ l ∉ S.ω.Λ b, z.val (sizeZMod S θ lam y j b l (ε l)) ≠ 0) :
    z.val (adjugateEqPerm S θ lam y hθ n o j₀ aevalEqPolynomial J) = ∑ τ : Fin d → Fin (S.r + 1),
      ((n j : F)⁻¹ ^ d * ∏ i, z.val (genFinsuppMembership_3 S θ lam y hθ j b (J i) (τ i)) *
        (if τ i ∈ S.ω.Λ b then 1 else z.val (sizeZMod S θ lam y j b (τ i) (ε (τ i))))) *
        z.val (genFinsuppMembership S θ lam y aevalEqPolynomial fun i => sizeZMod S θ lam y j b (τ i) (ε (τ i))) := by
  have hyb : y (j, b) ≠ 0 := fun h0 => hb (by
    rw [show valuationIdentity_4 S θ lam y j b = 0 from Subtype.ext h0, valueEqZero_2])
  have hValuePos_40 : ∀ l ∉ S.ω.Λ b, sizeZMod S θ lam y j b l (ε l) ≠ 0 := fun l hl h0 => hε l hl (by rw [h0, valueEqZero_2])
  rw [lamGtSizeZMod S θ lam y hθ n o w hy j₀ aevalEqPolynomial J j b hyb ε hε0 hValuePos_40]
  have hc : ∀ i l, genFinsuppMembership_3 S θ lam y hθ j b i l ∈ z.A := fun i l =>
    hA _ (lamMembership_6 S θ lam y hθ n aevalEqPolynomial j b i l)
  have hg : ∀ l, (if l ∈ S.ω.Λ b then 1 else sizeZMod S θ lam y j b l (ε l)) ∈ z.A := by
    intro l
    split_ifs
    · exact one_mem _
    · exact hA _ (sizeZModMemLam S θ lam y hθ n aevalEqPolynomial j b l (ε l))
  have hgvImpl : ∀ l, z.val (if l ∈ S.ω.Λ b then 1 else sizeZMod S θ lam y j b l (ε l)) =
      if l ∈ S.ω.Λ b then 1 else z.val (sizeZMod S θ lam y j b l (ε l)) := by
    intro l
    split_ifs
    · exact valuationEqOne z
    · rfl
  have hlj : ∀ τ : Fin d → Fin (S.r + 1),
      genFinsuppMembership S θ lam y aevalEqPolynomial (fun i => sizeZMod S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := by
    intro τ
    by_cases h0 : genFinsuppMembership S θ lam y aevalEqPolynomial (fun i => sizeZMod S θ lam y j b (τ i) (ε (τ i))) = 0
    · rw [h0]; exact zero_mem _
    · exact hA _ (framesMembership S θ lam y hθ n aevalEqPolynomial _
        (fun i => Finset.mem_image.2 ⟨(j, b, τ i, ε (τ i)), Finset.mem_univ _, rfl⟩) h0).2
  have hinv := hA _ (genMemLam S θ lam y hθ n aevalEqPolynomial j)
  have hp : ∀ τ : Fin d → Fin (S.r + 1), ∏ i, genFinsuppMembership_3 S θ lam y hθ j b (J i) (τ i) *
      (if τ i ∈ S.ω.Λ b then 1 else sizeZMod S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := fun τ =>
    prod_mem fun i _ => mul_mem (hc _ _) (hg _)
  have htermImpl : ∀ τ : Fin d → Fin (S.r + 1), (∏ i, genFinsuppMembership_3 S θ lam y hθ j b (J i) (τ i) *
      (if τ i ∈ S.ω.Λ b then 1 else sizeZMod S θ lam y j b (τ i) (ε (τ i)))) *
      genFinsuppMembership S θ lam y aevalEqPolynomial (fun i => sizeZMod S θ lam y j b (τ i) (ε (τ i))) ∈ z.A := fun τ =>
    mul_mem (hp τ) (hlj τ)
  rw [algebraMapInProof_2 z (pow_mem hinv _) (sum_mem fun τ _ => htermImpl τ), valuationEqUnder z hinv,
    castNeZeroNeEq_2 z _ (hy j).1 hinv, algebraMapEqSum z _ _ fun τ _ => htermImpl τ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [algebraMapInProof_2 z (hp τ) (hlj τ), prodIdentity_4 z _ _ fun i _ => mul_mem (hc _ _) (hg _)]
  rw [Finset.prod_congr rfl fun i _ => by rw [algebraMapInProof_2 z (hc _ _) (hg _), hgvImpl]]
  ring

end Corollaries.LogCotangent.GPointConditionCondition
