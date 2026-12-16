import P.AbcPolynomialMethod.NullSpaceVanishing.DepTotalDegree
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

variable [CardNatAbsCondition]

section lists

theorem sumIdentity_80 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]

theorem filterEqSum {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem univIdentity_6 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [filterEqSum, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section generic
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}

theorem comapNonneg (h1 : MvPolynomialAlgebraicNumbers) (x x' : submoduleInProof_6 (IhCases ι V)) : 0 ≤ comapInProof p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem comapEqZero (h1 : MvPolynomialAlgebraicNumbers) {x x' : submoduleInProof_6 (IhCases ι V)} (h : submoduleSubmodule_3 p dep N y x' ≤ submoduleSubmodule_3 p dep N y x) :
    comapInProof p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem comapBound_4 (h1 : MvPolynomialAlgebraicNumbers) (x x' x'' : submoduleInProof_6 (IhCases ι V)) :
    comapInProof p dep N y x x'' ≤ comapInProof p dep N y x x' + comapInProof p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem comapBound_3 (h1 : MvPolynomialAlgebraicNumbers) (x x' x'' : submoduleInProof_6 (IhCases ι V)) :
    comapInProof p dep N y x (x' ⊓ x'') ≤ comapInProof p dep N y x x' + comapInProof p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem depBound_16 (h1f : PrimeDepCondition_5) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l ≡ y w l [ZMOD (p : ℤ) ^ dep l]) :
    submoduleSubmodule_3 p dep N y (.atom (.t v T θ)) ≤ submoduleSubmodule_3 p dep N y (.atom (.t w T' θ)) := by
  show (submoduleDep_4 dep _ (wittVector_2 p _ (y v)) (valuationLtOne_2 T) (θ * N)).comap (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype ≤
    (submoduleDep_4 dep _ (wittVector_2 p _ (y w)) (valuationLtOne_2 T') (θ * N)).comap (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype
  exact Submodule.comap_mono (h1f p dep (y v) (y w) T T' (θ * N) hc hT)

theorem depBound_15 {x₀ b : submoduleInProof_6 (IhCases ι V)} {l : List (submoduleInProof_6 (IhCases ι V))} (hb : b ∈ l) :
    submoduleSubmodule_3 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l) ≤ submoduleSubmodule_3 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change submoduleSubmodule_3 p dep N y a ⊓ submoduleSubmodule_3 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ t) ≤ submoduleSubmodule_3 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

theorem sumLeRel {r : SubmoduleAtomRulesData ι V} {o : V} {dp : V → ι → ℝ} {R D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * comapInProof p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (comapInProof p dep N y r.S f.P + comapInProof p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / R)
    (hP : ∀ f ∈ r.pl, comapInProof p dep N y r.S f.P = D)
    (hz : ∀ f ∈ r.pl, comapInProof p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * comapInProof p dep N y r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + 1 / R := by
  have e : (r.pl.map fun f => dp r.z f.ϖ * f.g *
        (comapInProof p dep N y r.S f.P + comapInProof p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    sumIdentity_80 r.pl (fun f => dp r.z f.ϖ * f.g)
      (fun f => comapInProof p dep N y r.S f.P + comapInProof p dep N y r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [e] at hR
  exact hR

end generic

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem addBound_32 (hn : 0 < n) (l : subgroupInProof ι κ φ s) : subgroupInProof_11 ι κ φ n s l ≤ n := by
  rcases l with m | c | castGt | matrixMvPolynomial | u <;> simp [subgroupInProof_11] <;> omega

theorem inrMemSubgroup (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : subgroupInProof ι κ φ s) ∈ (subgroupInProof_10 κ i : Finset (subgroupInProof ι κ φ s)) := by
  simp [subgroupInProof_10]

theorem subgroupInclusion {i j : Fin s} (h : j ≤ i) : (subgroupInProof_10 κ j : Finset (subgroupInProof ι κ φ s)) ⊆ subgroupInProof_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupInProof_10] at hl ⊢
  exact hl.trans h

theorem subgroupInclusion_2 (i : Fin s) : (subgroupInProof_29 κ : Finset (subgroupInProof ι κ φ s)) ⊆ subgroupInProof_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupInProof_10, subgroupInProof_29] at hl ⊢

def subgroupMvPolynomial {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) :
    subgroupInProof ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

def subgroupInProof_22 (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    subgroupInProof ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem evalEqSubgroup {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : subgroupInProof ι κ φ s) :
    eval (fun a => w (e.symm a)) (subgroupMvPolynomial e ρ u i l) = subgroupInProof_22 ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [subgroupMvPolynomial, subgroupInProof_22] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem inrSubgroup (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (traceEnd ι n s k + 1)) (l : subgroupInProof ι κ φ s) :
    eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = subgroupInProof_22 ρ u i (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [eisensteinSeriesUpperHalfPlane, subgroupInProof_22]; split_ifs <;> rfl)

theorem subgroupInProof_46 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : subgroupInProof ι κ φ s) :
    subgroupInProof_22 ρ u i z l ≡ eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^ n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [subgroupInProof_22, eisensteinSeriesUpperHalfPlane]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem inrInl_14 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : subgroupInProof ι κ φ s) (hl : l ∈ (subgroupInProof_10 κ j : Finset (subgroupInProof ι κ φ s))) :
    eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl j)) l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [subgroupInProof_10] at hl; simp [eisensteinSeriesUpperHalfPlane, hl, hl.trans h])

theorem inlInr_42 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : subgroupInProof ι κ φ s) (hl : l ∈ (subgroupInProof_29 κ : Finset (subgroupInProof ι κ φ s))) :
    eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inl ()) l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [subgroupInProof_29] at hl <;> rfl

theorem elimTraceEnd_6 (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ} (hy : CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u))
    {v w : elimInProof_6 ι s (traceEnd ι n s k)} {l : subgroupInProof ι κ φ s}
    (h : eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u v l = eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ subgroupInProof_11 ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (addBound_32 hn l))

end spec

section main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem depBoundSubgroupInclusion (h1f : PrimeDepCondition_5) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ}
    (hy : CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)) (i : Fin s) :
    submoduleSubmodule_3 p (subgroupInProof_11 ι κ φ n s) N y' (natAddZeta (ι := ι) (φ := φ) (s := s) (k := k) κ n) ≤
      submoduleSubmodule_3 p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n i) :=
  depBound_16 h1f (subgroupInclusion_2 i) (fun l hl => elimTraceEnd_6 hn hy (inlInr_42 z ρ u i l hl))

theorem depBoundSubgroupInclusion_2 (h1f : PrimeDepCondition_5) (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {N : ℝ} {y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ}
    (hy : CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u)) {i j : Fin s} (h : j ≤ i) :
    submoduleSubmodule_3 p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n j) ≤
      submoduleSubmodule_3 p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n i) :=
  depBound_16 h1f (subgroupInclusion h) (fun l hl => elimTraceEnd_6 hn hy (inrInl_14 z ρ u h l hl))

theorem constantSizeCUnfold_2 (h1f : PrimeDepCondition_5) (h2 : C2Impl) (hL : toAffinePoint_2 ι κ φ n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k) (hp : CardNatAbsCondition.sz k < p) {N : ℝ} (hN : (CardNatAbsCondition.sz k : ℝ) ≤ N)
    {y' : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ φ s → ℤ} (hy : CoreCondition p n y' (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u))
    (i : Fin s) :
    submoduleSubmodule_3 p (subgroupInProof_11 ι κ φ n s) N y' (singleIdentityLeD (ι := ι) (φ := φ) (k := k) κ n i) ≤
      submoduleSubmodule_3 p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 (ι := ι) (φ := φ) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < CardNatAbsCondition.sz k := by exact_mod_cast (show 0 < CardNatAbsCondition.sz k by have := CardNatAbsCondition.factorialBound k; omega)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have hspecInProof : CardNatAbsCondition.normLePow (Fintype.card ι) n (intermediateFieldInProof_7 k s) < p := lt_trans hL.normLePow hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((intermediateFieldInProof_7 k s : ℕ) : ℝ) * (intermediateFieldInProof_2 k s * N) := by
    have h0 : (k : ℝ) / intermediateFieldInProof_2 k s ≤ intermediateFieldInProof_7 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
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
  intro q hq
  change (q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s)) ∈ submoduleDep_4 (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p)
    (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (y' (.inr (.inl i)))) (valuationLtOne_2 (subgroupInProof_10 κ i)) (intermediateFieldInProof_2 k s * N)
  have hQ : (q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s)) ∈ submoduleDep p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) 1 N :=
    depIffSupport.2 fun a ha => (depIffSupport_4.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤ CardNatAbsCondition.normLePow (Fintype.card ι) n (intermediateFieldInProof_7 k s)) →
      (q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s)) ∈ submoduleDep_4 (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p)
        (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) fun l => eval ω (subgroupMvPolynomial (Fintype.equivFin ι) ρ u i l)) (valuationLtOne_2 (subgroupInProof_10 κ i))
        (intermediateFieldInProof_2 k s * N + intermediateFieldInProof_2 k s * N) := by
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
    unfold singleIdentityLeD at hq
    have hmem := depBound_15 (p := p) (dep := subgroupInProof_11 ι κ φ n s) (N := N) (y := y')
      (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ n s)) ∈ submoduleDep_4 (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p)
      (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (y' (.inr (.inr (i, g))))) (valuationLtOne_2 (subgroupInProof_10 κ i)) (2 * intermediateFieldInProof_2 k s * N) at hmem
    have h3 := h1f p (subgroupInProof_11 ι κ φ n s) (y' (.inr (.inr (i, g))))
      (fun l => eval ω (subgroupMvPolynomial (Fintype.equivFin ι) ρ u i l)) (subgroupInProof_10 κ i) (subgroupInProof_10 κ i) (2 * intermediateFieldInProof_2 k s * N)
      (fun l _ => by
        show y' (.inr (.inr (i, g))) l ≡ eval ω (subgroupMvPolynomial (Fintype.equivFin ι) ρ u i l) [ZMOD (p : ℤ) ^ subgroupInProof_11 ι κ φ n s l]
        rw [logHeightLeFinrank]
        exact (hy _ l).of_dvd (pow_dvd_pow _ (addBound_32 hn l))) subset_rfl hmem
    rwa [show 2 * intermediateFieldInProof_2 k s * N = intermediateFieldInProof_2 k s * N + intermediateFieldInProof_2 k s * N by ring] at h3
  have key := h2 (Fintype.card ι) n (intermediateFieldInProof_7 k s) p hspecInProof (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof ι κ φ s) (subgroupInProof_11 ι κ φ n s)
    (subgroupMvPolynomial (Fintype.equivFin ι) ρ u i) k (subgroupInProof_10 κ i) N (intermediateFieldInProof_2 k s * N) (intermediateFieldInProof_2 k s * N) q (addBound_32 hn) hdegImpl
    (mul_pos hθ hNpos) hM hQ hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine h1f p (subgroupInProof_11 ι κ φ n s) (fun l => eval (fun a => z ((Fintype.equivFin ι).symm a))
    (subgroupMvPolynomial (Fintype.equivFin ι) ρ u i l)) (y' (.inr (.inl i))) (subgroupInProof_10 κ i) (subgroupInProof_10 κ i) (intermediateFieldInProof_2 k s * N)
    (fun l _ => ?_) subset_rfl key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (subgroupMvPolynomial (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p : ℤ) ^ subgroupInProof_11 ι κ φ n s l]
  rw [evalEqSubgroup]
  exact ((subgroupInProof_46 (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
    (pow_dvd_pow _ (addBound_32 hn l))

end main

section valueEqZero_23

def constantSizeCInProof (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * eCImpl k)
def eRImpl (k s : ℕ) : ℝ := 1 / ((CardNatAbsCondition.sz k : ℝ) * (mvPolynomialBound k s 1 * eCImpl k))

private theorem valuePos_28 {k : ℕ} (hk : 1 ≤ k) : 0 < eCImpl k := by
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  unfold eCImpl
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hk0Impl 2))

theorem powLeOne {k : ℕ} (hk : 1 ≤ k) : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1Impl
  rw [div_le_one (by linarith)]
  unfold eCImpl
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

private theorem valuePos_24 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < mvPolynomialBound k s j := by
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvPolynomialBound
  rw [if_neg hj]
  apply mul_pos
  · unfold mvPolynomialGt
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hk0Impl))
  · exact pow_pos (div_pos (valuePos_28 hk) (pow_pos hk0Impl 2)) _

theorem unfoldIfNegLe {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : mvPolynomialBound k s 1 ≤ mvPolynomialBound k s j := by
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvPolynomialBound
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold mvPolynomialGt; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (valuePos_28 hk).le (sq_nonneg _)) (powLeOne hk) (by omega)

end valueEqZero_23

theorem valuePosOneNeZero : evalDistinct_5 := by
  intro h1 h1f h2 ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL z ρ u x p _ N y' dp dq hρ hu hp hN hPowBound_4 hy hdpImpl
    hMatrixBound hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := valuePos_28 hk
  have hc1 : 0 < mvPolynomialBound k s 1 := valuePos_24 hk one_ne_zero
  have hR0Impl : (0 : ℝ) < CardNatAbsCondition.sz k := by exact_mod_cast (show 0 < CardNatAbsCondition.sz k by have := CardNatAbsCondition.factorialBound k; omega)
  have hA : 0 ≤ constantSizeCInProof k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ eRImpl k s := (one_div_pos.2 (mul_pos hR0Impl (mul_pos hc1 he))).le
  let r : ℕ → ℝ := fun j =>
    if h : j < s then comapInProof p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n ⟨j, h⟩) (subgroupElim κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = comapInProof p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n i) (subgroupElim κ n x i) :=
    fun i => dif_pos i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact comapNonneg h1 _ _
    · exact le_rfl
  have hSYImpl : ∀ i : Fin s, comapInProof p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n i) (natAddZeta κ n) = 0 :=
    fun i => comapEqZero h1 (depBoundSubgroupInclusion h1f hn hy i)
  have extInProof_4 : ∀ i j : Fin s, j ≤ i → comapInProof p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n i) (submoduleSubgroup_2 κ n j) = 0 :=
    fun i j h => comapEqZero h1 (depBoundSubgroupInclusion_2 h1f hn hy h)
  have hSLeSubmoduleCompletion : ∀ i : Fin s, comapInProof p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n i) (singleIdentityLeD κ n i) = 0 :=
    fun i => comapEqZero h1 (constantSizeCUnfold_2 h1f h2 hL hk hn hρ hu hp hN hy i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      comapInProof p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n i) (subgroupElim_3 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (hSYImpl i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [subgroupElim_3, dif_pos hjs, Finset.sum_range_succ]
      refine (comapBound_3 h1 _ _ _).trans ?_
      have h2' := comapBound_4 (p := p) (dep := subgroupInProof_11 ι κ φ n s) (N := N) (y := y') h1 (submoduleSubgroup_2 κ n i)
        (submoduleSubgroup_2 κ n ⟨j, hjs⟩) (subgroupElim κ n x ⟨j, hjs⟩)
      rw [extInProof_4 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have hstepImpl : ∀ i : Fin s, r i ≤ constantSizeCInProof k * ∑ j ∈ Finset.range i, r j + eRImpl k s := by
    intro i
    rw [hrj i]
    have hRangeEqSumNonneg_2 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : comapInProof p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleIdentityLeD κ n i ⊓ natAddZeta κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (comapBound_3 h1 _ _ _).trans ?_
      rw [hSYImpl i, add_zero]
      refine (comapBound_3 h1 _ _ _).trans ?_
      rw [hSLeSubmoduleCompletion i, add_zero]
      exact hpre i i le_rfl
    have hD0 := comapNonneg (p := p) (dep := subgroupInProof_11 ι κ φ n s) (N := N) (y := y') h1 (submoduleSubgroup_2 κ n i)
      (subgroupElim_3 κ n x i ⊓ singleIdentityLeD κ n i ⊓ natAddZeta κ n)
    have hClosedBallMembership := comapNonneg (p := p) (dep := subgroupInProof_11 ι κ φ n s) (N := N) (y := y') h1 (submoduleSubgroup_2 κ n i) (subgroupElim κ n x i)
    have hmem : subgroupElim_4 κ n x i (subgroupElim_3 κ n x i) ∈ (subgroupElim_2 ι κ φ n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).pl.map fun f =>
        dp (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) := by
      simp only [subgroupElim_4, List.map_map, Function.comp_def, hdpImpl]
      exact univIdentity_6 _ _
    have hrule : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) - intermediateFieldInProof_14 k s (i + 1) (subEvalIdentity x i)) *
          comapInProof p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n i) (subgroupElim κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) *
          comapInProof p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleIdentityLeD κ n i ⊓ natAddZeta κ n) + 1 / (CardNatAbsCondition.sz k : ℝ) := by
      have h := sumLeRel (dep := subgroupInProof_11 ι κ φ n s) (N := N) (y := y') (o := (.inl () : elimInProof_6 ι s (traceEnd ι n s k)))
        (dp := dp) (R := (CardNatAbsCondition.sz k : ℝ))
        (D := comapInProof p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleIdentityLeD κ n i ⊓ natAddZeta κ n)) (hR _ hmem)
        (fun f hf => by obtain ⟨pairIdentity, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨pairIdentity, -, rfl⟩ := List.mem_map.1 hf
          exact comapEqZero h1 (depBound_16 h1f (Finset.singleton_subset_iff.2 (inrMemSubgroup i i pairIdentity))
            (fun l _ => Int.ModEq.refl _)))
      rw [hsum] at h
      exact h
    have hXInProof_3 := hMatrixBound.2.1 i
    have hXInProof_2 := hMatrixBound.2.2 i
    have hS0 : 0 ≤ ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) :=
      Finset.sum_nonneg fun f hf => mul_nonneg (hMatrixBound.1 i f (Finset.mem_filter.1 hf).2) (le_max_left _ _)
    have hc : mvPolynomialBound k s 1 ≤ mvPolynomialBound k s (i + 1) := unfoldIfNegLe hk (by omega)
    have hcpos : 0 < mvPolynomialBound k s (i + 1) := valuePos_24 hk (by omega)
    have heImpl : eCImpl k ≠ 0 := he.ne'
    have hOneLeC_3 : mvPolynomialBound k s 1 ≠ 0 := hc1.ne'
    have hR' : (CardNatAbsCondition.sz k : ℝ) ≠ 0 := hR0Impl.ne'
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true), dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)
    set X := comapInProof p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n i) (subgroupElim κ n x i)
    set D := comapInProof p (subgroupInProof_11 ι κ φ n s) N y' (submoduleSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleIdentityLeD κ n i ⊓ natAddZeta κ n)
    set subringInProof_5 := ∑ j ∈ Finset.range i, r j
    set c := mvPolynomialBound k s (i + 1)
    have h3 : c * eCImpl k * X ≤ c * (k : ℝ) ^ 2 / 3 * subringInProof_5 + 1 / (CardNatAbsCondition.sz k : ℝ) := by
      have h4 : c * eCImpl k * X ≤ (S0 - intermediateFieldInProof_14 k s (i + 1) (subEvalIdentity x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith) hClosedBallMembership
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * subringInProof_5 := mul_le_mul hXInProof_2 hD hD0 (by linarith)
      linarith
    have hce : 0 < c * eCImpl k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * eCImpl k * (constantSizeCInProof k * subringInProof_5 + eRImpl k s) = c * (k : ℝ) ^ 2 / 3 * subringInProof_5 + c / ((CardNatAbsCondition.sz k : ℝ) * mvPolynomialBound k s 1) := by
      unfold constantSizeCInProof eRImpl
      field_simp
    have e2 : 1 / (CardNatAbsCondition.sz k : ℝ) ≤ c / ((CardNatAbsCondition.sz k : ℝ) * mvPolynomialBound k s 1) := by
      rw [div_le_div_iff₀ hR0Impl (mul_pos hR0Impl hc1)]
      nlinarith
    rw [e1]
    linarith
  have hExpIdentity_4 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + eRImpl k s ≤ (constantSizeCInProof k + 2) ^ j * eRImpl k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ constantSizeCInProof k * ∑ j' ∈ Finset.range j, r j' + eRImpl k s := hstepImpl ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ constantSizeCInProof k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := hstepImpl i
  have h6Impl := hExpIdentity_4 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left h6Impl (by linarith : (0 : ℝ) ≤ constantSizeCInProof k + 2)
  have bInProof_3 : arithmeticConstantTuple k s i / (CardNatAbsCondition.sz k : ℝ) = (constantSizeCInProof k + 2) ^ ((i : ℕ) + 1) * eRImpl k s := by
    unfold arithmeticConstantTuple constantSizeCInProof eRImpl
    rw [mul_one_div, div_div]
    ring
  rw [bInProof_3, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end Arithmetic.ConstantTuple.RuleSystem
