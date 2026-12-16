import P.AbcPolynomialMethod.TowerConstants.DepthCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.LeTransLtOfLtOfLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial AbcPolynomialMethod
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

theorem sumBound_87 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, 0 ≤ w f ∧ c f ≤ D) :
    (L.map fun f => w f * c f).sum ≤ (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)).2 (h a (by simp)).1)
      (ih fun f hf => h f (List.mem_cons_of_mem a hf))

theorem rangeLePow_13 {r : ℕ → ℝ} {A B : ℝ} {s : ℕ} (hr : ∀ j, 0 ≤ r j) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (step : ∀ i < s, r i ≤ A * ∑ j ∈ Finset.range i, r j + B) :
    ∀ j ≤ s, ∑ j' ∈ Finset.range j, r j' + B ≤ (A + 2) ^ j * B := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h' := step j (by omega)
    have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr j
    have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ A + 2)
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [mul_nonneg hA hB]

section General
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ}

theorem subfieldEqZero_2 {y y' : ι → ℤ} {T : Finset ι} {x : ℝ} {F : idealMvPowerSeries (PrimeFieldClosure p) dep} (hx : 0 ≤ x)
    (idealIdentity_2 : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) (hF : F ∈ submoduleDep_4 dep (PrimeFieldClosure p) (wittVector_2 p (PrimeFieldClosure p) y) (valuationLtOne_2 T) x) :
    ev (PrimeFieldClosure p) dep (wittVector_2 p (PrimeFieldClosure p) y') F = 0 := by
  have h := depEqZero_2.1 (depInProof_27 p dep y y' T T x idealIdentity_2 subset_rfl hF) 0 (by simpa [asIdealEqP] using hx)
  rwa [depEqOne, Module.End.one_apply] at h

theorem lenBound_3 {N e : ℝ} {k : ℕ} {y : V → ι → ℤ} {len : submoduleInProof_6 (IhCases ι V) → submoduleInProof_6 (IhCases ι V) → ℝ}
    (bGt : PrimesSubNormFinrankData p dep N e k y len) (hN : 0 ≤ N) {z w : V} {T T' : Finset ι} {a c : ℝ} (hT : T.Nonempty)
    (sub : T ⊆ T') (hc : a + 2 * e ≤ c) (idealIdentity_2 : ∀ l ∈ T, y w l ≡ y z l [ZMOD (p : ℤ) ^ dep l]) :
    len (.atom (.t z T' a)) (.atom (.t w T c)) ≤ 1 / k :=
  bGt.upper z w [] T T' a c hT sub fun _ _ h =>
    subfieldEqZero_2 (mul_nonneg (by linarith) hN) idealIdentity_2 (h w List.mem_cons_self)
end General

def elimInProof_55 {ι : Type} {s B : ℕ} (e : ℝ) : elimInProof_6 ι s B → ℝ
  | .inr (.inl i) => (3 + 2 * ((s : ℝ) - (i : ℕ))) * e
  | _ => 0

theorem mulLeElim {ι : Type} {s B : ℕ} {e : ℝ} (he : 0 ≤ e) (i : Fin s) :
    3 * e ≤ elimInProof_55 e (.inr (.inl i) : elimInProof_6 ι s B) ∧ elimInProof_55 e (.inr (.inl i) : elimInProof_6 ι s B) ≤ (3 + 2 * s) * e := by
  have h₁ : ((i : ℕ) : ℝ) ≤ s := Nat.cast_le.2 i.2.le
  have h₂ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) he, mul_le_mul_of_nonneg_right (by linarith) he⟩

variable [CardNatAbsCondition] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
  {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {N e : ℝ}
  {y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ} {len : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k))) → submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k))) → ℝ}

theorem bGtSubgroup_2 (span : C2Impl) (hL : toAffinePoint_2 ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : CardNatAbsCondition.sz k < p) (hN : 0 < N) (hy : CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (bGt : PrimesSubNormFinrankData p (subgroupInProof_11 ι κ φ n s) N e (CardNatAbsCondition.sz k) y' len) (i : Fin s) {a : ℝ} (ha : a + 5 * e ≤ intermediateFieldInProof_2 k s) :
    len (.atom (.t (.inr (.inl i)) (subgroupInProof_10 κ i) a)) (singleIdentityLeD κ n i) ≤ 1 / (CardNatAbsCondition.sz k : ℕ) := by
  have hθ := hL.pos
  have hOneLeExp := LengthFilterLeOfFnEqMapTheory.oneBound_35 (s := s) hk
  have dep : ∀ l, subgroupInProof_11 ι κ φ n s l ≤ n := fun l => by unfold subgroupInProof_11; split <;> omega
  obtain ⟨ws, hws, mem⟩ : ∃ ws, (singleIdentityLeD κ n i : submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k)))) =
      zMod_41 (.inr (.inr (i, fun _ => 0))) ws (subgroupInProof_10 κ i) (2 * intermediateFieldInProof_2 k s) ∧ ∀ g, .inr (.inr (i, traceEnd_2 g)) ∈ ws := by
    classical
    refine ⟨(Finset.univ : Finset (ι → Fin (resultantIffRoots ι n s k + 1))).toList.map fun g => .inr (.inr (i, traceEnd_2 g)), ?_,
      fun g => List.mem_map.2 ⟨g, by simp, rfl⟩⟩
    unfold singleIdentityLeD zMod_41
    rw [List.map_map]
    rfl
  rw [hws]
  refine bGt.upper _ _ ws _ _ a _ ⟨_, LengthFilterLeOfFnEqMapTheory.inrMembership_2 i⟩ subset_rfl fun q hq hind => ?_
  have hx : (1 + 3 * e) * intermediateFieldInProof_2 k s ≤ 2 * intermediateFieldInProof_2 k s - a - 2 * e := by nlinarith
  generalize 2 * intermediateFieldInProof_2 k s - a - 2 * e = x at hx hind
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hM : ((k : ℕ) : ℝ) * ((1 + 3 * e) * N) ≤ ((intermediateFieldInProof_7 k s : ℕ) : ℝ) * (x * N) := by
    have h0 : (k : ℝ) / intermediateFieldInProof_2 k s ≤ intermediateFieldInProof_7 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    calc (k : ℝ) * ((1 + 3 * e) * N) ≤ intermediateFieldInProof_7 k s * intermediateFieldInProof_2 k s * ((1 + 3 * e) * N) :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
      _ = intermediateFieldInProof_7 k s * ((1 + 3 * e) * intermediateFieldInProof_2 k s * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hN.le) (Nat.cast_nonneg _)
  have hdegImpl : ∀ l, (subgroupMvPolynomial (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [subgroupMvPolynomial, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [subgroupMvPolynomial]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [subgroupMvPolynomial]
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ CardNatAbsCondition.normLePow (Fintype.card ι) n (intermediateFieldInProof_7 k s)) →
      q ∈ submoduleDep_4 (subgroupInProof_11 ι κ φ n s) (PrimeFieldClosure p) (wittVector_2 p (PrimeFieldClosure p) fun l => eval ω (subgroupMvPolynomial (Fintype.equivFin ι) ρ u i l))
        (valuationLtOne_2 (subgroupInProof_10 κ i)) (0 + x * N) := by
    intro ω hω
    let g₀ : ι → Fin (resultantIffRoots ι n s k + 1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (traceEnd ι n s k + 1) := traceEnd_2 g₀
    have hg : ∀ m, (g m : ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have hScIdentity_4 : ω = fun a => (g ((Fintype.equivFin ι).symm a) : ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have logHeightLeFinrank : ∀ l, eval ω (subgroupMvPolynomial (Fintype.equivFin ι) ρ u i l) =
        eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [inrSubgroup, hScIdentity_4]
      exact evalEqSubgroup (Fintype.equivFin ι) ρ u i (fun m => (g m : ℤ)) l
    rw [zero_add]
    refine depInProof_27 p (subgroupInProof_11 ι κ φ n s) (y' (.inr (.inr (i, g)))) _ (subgroupInProof_10 κ i) (subgroupInProof_10 κ i) (x * N) (fun l _ => ?_) subset_rfl
      (hind _ (List.mem_cons_of_mem _ (mem g₀)))
    show y' (.inr (.inr (i, g))) l ≡ eval ω (subgroupMvPolynomial (Fintype.equivFin ι) ρ u i l) [ZMOD (p : ℤ) ^ subgroupInProof_11 ι κ φ n s l]
    rw [logHeightLeFinrank]
    exact (hy _ l).of_dvd (pow_dvd_pow _ (dep l))
  have key := span (Fintype.card ι) n (intermediateFieldInProof_7 k s) p (lt_trans hL.normLePow hp) (PrimeFieldClosure p) (subgroupInProof ι κ φ s) (subgroupInProof_11 ι κ φ n s)
    (subgroupMvPolynomial (Fintype.equivFin ι) ρ u i) k (subgroupInProof_10 κ i) ((1 + 3 * e) * N) (x * N) 0 q dep hdegImpl (mul_pos hx0 hN) hM
    (depIffSupport.2 fun a ha => (depIffSupport_4.1 hq a ha).le) hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine subfieldEqZero_2 le_rfl (fun l _ => ?_) key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (subgroupMvPolynomial (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ subgroupInProof_11 ι κ φ n s l]
  rw [evalEqSubgroup]
  exact ((subgroupInProof_46 (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd (pow_dvd_pow _ (dep l))

theorem completionIdentityIntermediate (span : C2Impl) (hL : toAffinePoint_2 ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c)) (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : CardNatAbsCondition.sz k < p) (hN : 0 < N) (hy : CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (completionIdentity : (2 * s + 8) * e ≤ intermediateFieldInProof_2 k s) (rbInProof : (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / intermediateFieldInProof_2 k s) ≤ CardNatAbsCondition.sz k)
    (bGt : PrimesSubNormFinrankData p (subgroupInProof_11 ι κ φ n s) N e (CardNatAbsCondition.sz k) y' len) {x : CardZModCondition ι φ s k}
    {dp : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (hdpImpl : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f) (hMatrixBound : FilterExpCondition_3 x dq)
    (hR : RulesSumCondition_3 (subgroupElim_2 ι κ φ n s k x) (elimInProof_55 e) len dp (2 * e) (1 / (CardNatAbsCondition.sz k : ℕ))) (i : Fin s) :
    len (.atom (.t (.inr (.inl i)) (subgroupInProof_10 κ i) (elimInProof_55 e (.inr (.inl i) : elimInProof_6 ι s (traceEnd ι n s k))))) (subgroupElim κ n x i) < 1 := by
  have hθ := hL.pos
  have k1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR0Impl : (0 : ℝ) < CardNatAbsCondition.sz k := by exact_mod_cast (show 0 < CardNatAbsCondition.sz k by have := CardNatAbsCondition.factorialBound k; omega)
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (CardNatAbsCondition.sz k : ℕ) := ⟨_, rfl⟩
  have hValuePos_3 : 0 < η := hη ▸ one_div_pos.2 hR0Impl
  let S : Fin s → submoduleInProof_6 (IhCases (subgroupInProof ι κ φ s) (elimInProof_6 ι s (traceEnd ι n s k))) := fun i =>
    .atom (.t (.inr (.inl i)) (subgroupInProof_10 κ i) (elimInProof_55 e (.inr (.inl i) : elimInProof_6 ι s (traceEnd ι n s k))))
  have top : ∀ i : Fin s, elimInProof_55 e (.inr (.inl i) : elimInProof_6 ι s (traceEnd ι n s k)) + 5 * e ≤ intermediateFieldInProof_2 k s := fun i => by
    linarith [(mulLeElim (ι := ι) (B := traceEnd ι n s k) he i).2]
  let r : ℕ → ℝ := fun j => if h : j < s then len (S ⟨j, h⟩) (subgroupElim κ n x ⟨j, h⟩) + η else 0
  have hrj : ∀ i : Fin s, r i = len (S i) (subgroupElim κ n x i) + η := fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact add_nonneg (bGt.nonneg _ _) hValuePos_3.le
    · exact le_rfl
  have hSYImpl : ∀ i : Fin s, len (S i) (natAddZeta κ n) ≤ η := fun i => hη ▸
    lenBound_3 bGt hN.le ⟨_, LengthFilterLeOfFnEqMapTheory.inrMembership_3⟩ (subgroupInclusion_2 i) (by linarith [top i])
      fun l hl => elimTraceEnd_6 hn hy (inlInr_42 z ρ u i l hl)
  have extInProof_4 : ∀ i j : Fin s, j < i → len (S i) (S j) ≤ η := fun i j h => by
    rw [hη]
    refine lenBound_3 bGt hN.le ⟨_, LengthFilterLeOfFnEqMapTheory.inrMembership_2 j⟩ (subgroupInclusion h.le) ?_
      fun l hl => elimTraceEnd_6 hn hy (inrInl_14 z ρ u h.le l hl)
    have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast (show (j : ℕ) + 1 ≤ i from h)
    show (3 + 2 * ((s : ℝ) - (i : ℕ))) * e + 2 * e ≤ (3 + 2 * ((s : ℝ) - (j : ℕ))) * e
    nlinarith
  have hSLeSubmoduleCompletion : ∀ i : Fin s, len (S i) (singleIdentityLeD κ n i) ≤ η := fun i => hη ▸
    bGtSubgroup_2 span hL hk hn hρ hu hp hN hy he bGt i (top i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i → len (S i) (subgroupElim_3 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' + η := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add]
      exact hSYImpl i
    | succ j ih =>
      intro hj
      have hjs : j < s := lt_of_le_of_lt (Nat.le_of_succ_le hj) i.2
      rw [subgroupElim_3, dif_pos hjs, Finset.sum_range_succ]
      refine (bGt.inf_le _ _ _).trans ?_
      have h₁ := bGt.triangle (S i) (S ⟨j, hjs⟩) (subgroupElim κ n x ⟨j, hjs⟩)
      have h₂ := extInProof_4 i ⟨j, hjs⟩ hj
      have h₃ : r j = _ := hrj ⟨j, hjs⟩
      have h₄ := ih (by omega)
      change _ + len (S i) (subgroupElim κ n x ⟨j, hjs⟩) ≤ _
      linarith
  have hstepImpl : ∀ i : Fin s, r i ≤ 8 * (k : ℝ) ^ 4 * ∑ j ∈ Finset.range i, r j + (32 * k ^ 4 + 1 + 1 / intermediateFieldInProof_2 k s) * η := by
    intro i
    rw [hrj i]
    have hRangeEqSumNonneg_2 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : len (S i) (subgroupElim_3 κ n x i ⊓ singleIdentityLeD κ n i ⊓ natAddZeta κ n) ≤ ∑ j ∈ Finset.range i, r j + 3 * η := by
      linarith [bGt.inf_le (S i) (subgroupElim_3 κ n x i ⊓ singleIdentityLeD κ n i) (natAddZeta κ n), bGt.inf_le (S i) (subgroupElim_3 κ n x i) (singleIdentityLeD κ n i),
        hSYImpl i, hSLeSubmoduleCompletion i, hpre i i le_rfl]
    have hClosedBallMembership := bGt.nonneg (S i) (subgroupElim κ n x i)
    have hsum : ((subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).pl.map fun f =>
        dp (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) := by
      simp only [subgroupElim_4, List.map_map, Function.comp_def, hdpImpl]
      exact univIdentity_6 _ _
    have hrule := (hR _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)).trans (add_le_add
      (sumBound_87 _ _ _ (∑ j ∈ Finset.range i, r j + 3 * η + η) fun f hf => by
        obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
        refine ⟨mul_nonneg ((hMatrixBound.1 i f₀ (List.mem_filter.1 hf₀).2).trans_eq (hdpImpl i f₀).symm) (le_max_left _ _),
          add_le_add hD ?_⟩
        rw [hη]
        exact lenBound_3 bGt hN.le (Finset.singleton_nonempty _)
          (Finset.singleton_subset_iff.2 (inrMemSubgroup i i f₀)) 
          ((add_le_add le_rfl (by linarith : 2 * e ≤ 5 * e)).trans (top i))
          fun l _ => Int.ModEq.refl _) hη.ge)
    erw [hsum] at hrule
    change (_ - intermediateFieldInProof_14 k s (i + 1) (subEvalIdentity x i) - 2 * e) * len (S i) (subgroupElim κ n x i) ≤ _ at hrule
    have hXInProof_3 := hMatrixBound.2.1 i
    have hXInProof_2 := hMatrixBound.2.2 i
    have hc1 : mvPolynomialBound k s 1 * eCImpl k = 20 * (k : ℝ) ^ 2 * intermediateFieldInProof_2 k s := by unfold intermediateFieldInProof_2; field_simp
    have hc : 20 * intermediateFieldInProof_2 k s ≤ mvPolynomialBound k s (i + 1) * eCImpl k :=
      calc 20 * intermediateFieldInProof_2 k s ≤ 20 * (k : ℝ) ^ 2 * intermediateFieldInProof_2 k s := mul_le_mul_of_nonneg_right (by nlinarith) hθ.le
        _ ≤ _ := hc1 ▸ mul_le_mul_of_nonneg_right (unfoldIfNegLe hk (by omega)) (valueNonneg_99 k)
    have hPowLeT_2 : mvPolynomialBound k s (i + 1) * (k : ℝ) ^ 2 / 3 = mvPolynomialBound k s (i + 1) * eCImpl k / 2 * (8 * k ^ 4) := by
      unfold eCImpl; field_simp; ring
    rw [hPowLeT_2] at hXInProof_2
    generalize ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) = S₀
      at hrule hXInProof_3 hXInProof_2
    generalize len (S i) (subgroupElim κ n x i) = X at hrule hClosedBallMembership
    generalize ∑ j ∈ Finset.range i, r j = subringInProof_5 at hrule hRangeEqSumNonneg_2
    generalize mvPolynomialBound k s (i + 1) * eCImpl k = c at hc hXInProof_3 hXInProof_2
    have h₁ : c / 2 * X ≤ (S₀ - intermediateFieldInProof_14 k s (i + 1) (subEvalIdentity x i) - 2 * e) * X :=
      mul_le_mul_of_nonneg_right (by nlinarith) hClosedBallMembership
    have h₂ : S₀ * (subringInProof_5 + 3 * η + η) ≤ c / 2 * (8 * k ^ 4) * (subringInProof_5 + 3 * η + η) :=
      mul_le_mul_of_nonneg_right hXInProof_2 (by linarith)
    have h₃ : η ≤ c / 2 * (1 / intermediateFieldInProof_2 k s * η) := by
      rw [← mul_assoc, mul_one_div]
      exact le_mul_of_one_le_left hValuePos_3.le ((one_le_div hθ).2 (by linarith))
    have h₄ : X ≤ 8 * k ^ 4 * (subringInProof_5 + 3 * η + η) + 1 / intermediateFieldInProof_2 k s * η :=
      le_of_mul_le_mul_left (a := c / 2) (by rw [mul_add, ← mul_assoc]; linarith) (by linarith)
    linarith
  have hB : 0 < (32 * (k : ℝ) ^ 4 + 1 + 1 / intermediateFieldInProof_2 k s) * η := by positivity
  have aMemIntermediateField := rangeLePow_13 hr0 (by positivity) hB.le (fun j hj => hstepImpl ⟨j, hj⟩) s le_rfl
  have one := Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_range.2 i.2)
  have last : (8 * (k : ℝ) ^ 4 + 2) ^ s * ((32 * k ^ 4 + 1 + 1 / intermediateFieldInProof_2 k s) * η) ≤ 1 := by
    rw [← mul_assoc, hη, mul_one_div, div_le_one hR0Impl]
    exact rbInProof
  have := hrj i
  change len (S i) (subgroupElim κ n x i) < 1
  linarith

end Arithmetic.ConstantTuple.RuleSystem
