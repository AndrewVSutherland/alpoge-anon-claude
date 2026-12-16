import P.AbcPolynomialMethod.NumberFieldAtomBounds.NumberFieldCardCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem.Over
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)
variable [CardNatAbsCondition]

namespace CardPrimeCondition_4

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
  {y : V → ι → WittVectorSubfieldCarrier p}

theorem depNonneg_3 (h1 : PrimeDepCondition_7) (x x' : submoduleInProof_6 (IhCases ι V)) : 0 ≤ evalSubmoduleSubfield p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1

theorem depEqZero_11 (h1 : PrimeDepCondition_7) {x x' : submoduleInProof_6 (IhCases ι V)}
    (h : submoduleDep_8 p dep N y x' ≤ submoduleDep_8 p dep N y x) :
    evalSubmoduleSubfield p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h

theorem depBound_19 (h1 : PrimeDepCondition_7) (x x' x'' : submoduleInProof_6 (IhCases ι V)) :
    evalSubmoduleSubfield p dep N y x x'' ≤ evalSubmoduleSubfield p dep N y x x' + evalSubmoduleSubfield p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1

theorem depBound_18 (h1 : PrimeDepCondition_7) (x x' x'' : submoduleInProof_6 (IhCases ι V)) :
    evalSubmoduleSubfield p dep N y x (x' ⊓ x'') ≤ evalSubmoduleSubfield p dep N y x x' + evalSubmoduleSubfield p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1

theorem submoduleDepBound_9 (hloc : PrimeDepCondition_4) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l = y w l) :
    submoduleDep_8 p dep N y (.atom (.t v T θ)) ≤ submoduleDep_8 p dep N y (.atom (.t w T' θ)) := by
  show (submoduleDep_4 dep _ (y v) (valuationLtOne_2 T) (θ * N)).comap (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype ≤
    (submoduleDep_4 dep _ (y w) (valuationLtOne_2 T') (θ * N)).comap (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype
  exact Submodule.comap_mono (hloc p dep (y v) (y w) T T' (θ * N)
      (fun l hl _ _ => by rw [hc l hl]) hT)

omit [Fintype ι] in
theorem submoduleDepBound_11 {x₀ b : submoduleInProof_6 (IhCases ι V)} {l : List (submoduleInProof_6 (IhCases ι V))} (hb : b ∈ l) :
    submoduleDep_8 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l) ≤ submoduleDep_8 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change submoduleDep_8 p dep N y a ⊓ submoduleDep_8 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ t) ≤ submoduleDep_8 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)

end generic

theorem sumLeRel {ι V : Type} {len : submoduleInProof_6 (IhCases ι V) → submoduleInProof_6 (IhCases ι V) → ℝ} {r : SubmoduleAtomRulesData ι V} {o : V}
    {dp : V → ι → ℝ} {e D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
          (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e)
    (hP : ∀ f ∈ r.pl, len r.S f.P = D) (hz : ∀ f ∈ r.pl, len r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + e := by
  have h : (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    sumIdentity_80 r.pl (fun f => dp r.z f.ϖ * f.g)
        (fun f => len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [h] at hR
  exact hR

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem addBound_32 (hn : 0 < n) (l : subgroupInProof ι κ φ s) : subgroupInProof_11 ι κ φ n s l ≤ n := by
  rcases l with m | c | castGt | matrixMvPolynomial | u <;> simp [subgroupInProof_11]; omega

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

end spec

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype κ] in
theorem valuesValuationBound {z : ι → WittVectorSubfieldCarrier p} {ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)} {pl : ℕ → ι}
    {v w : elimInProof_6 ι s (traceEnd ι n s k)} {l : subgroupInProof ι κ Unit s}
    (h : elimTraceEnd_2 (s := s) (k := k) n z ρ pl v l = elimTraceEnd_2 (s := s) (k := k) n z ρ pl w l) :
    valuesInProof (s := s) (k := k) n z ρ pl v l = valuesInProof (s := s) (k := k) n z ρ pl w l := by
  simp only [valuesInProof, Pt.valuationBound_3, h]

theorem inrInl_29 (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    {i j : Fin s}
    (h : j ≤ i) (l : subgroupInProof ι κ Unit s) (hl : l ∈ (subgroupInProof_10 κ j : Finset (subgroupInProof ι κ Unit s))) :
    elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l =
        elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u
  all_goals first
    | rfl
    | (simp [subgroupInProof_10] at hl; simp [elimTraceEnd_2, hl, hl.trans h])

theorem inlInr_67 (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (i : Fin s)
    (l : subgroupInProof ι κ Unit s) (hl : l ∈ (subgroupInProof_29 κ : Finset (subgroupInProof ι κ Unit s))) :
    elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inl ()) l =
        elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u <;> simp [subgroupInProof_29] at hl <;> rfl

def subgroupMvPolynomial_2 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i : Fin s) :
    subgroupInProof ι κ Unit s → MvPolynomial (Fin d) (WittVectorSubfieldCarrier p)
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, _))) => X (e (pl j))
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

omit [Fintype κ] in
theorem evalIdentity_162 {d : ℕ} (e : ι ≃ Fin d) (z : ι → WittVectorSubfieldCarrier p)
    (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (traceEnd ι n s k + 1)) (l : subgroupInProof ι κ Unit s) :
    eval (fun a => ((g (e.symm a) : ℕ) : WittVectorSubfieldCarrier p)) (subgroupMvPolynomial_2 e ρ pl i l) =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [subgroupMvPolynomial_2, elimTraceEnd_2] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

omit [Fintype κ] in
theorem evalIdentity_160 {d : ℕ} (e : ι ≃ Fin d) {z : ι → WittVectorSubfieldCarrier p}
    {ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)}
    (pl : ℕ → ι) (i : Fin s) (hρ : ∀ c, eval z (ρ c) = 0) (l : subgroupInProof ι κ Unit s) :
    eval (fun a => z (e.symm a)) (subgroupMvPolynomial_2 e ρ pl i l) =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [subgroupMvPolynomial_2, elimTraceEnd_2] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def, hρ]

end values

section main
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem submoduleDepValues_2 (hloc : PrimeDepCondition_4) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (pl : ℕ → ι) (N : ℝ)
    (i : Fin s) :
    submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl)
        (natAddZeta (ι := ι) (φ := Unit) (s := s) (k := k) κ n) ≤
      submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl)
          (submoduleSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  submoduleDepBound_9 hloc (subgroupInclusion_2 i) (fun l hl => valuesValuationBound (inlInr_67 z ρ pl i l hl))

theorem submoduleDepValues_3 (hloc : PrimeDepCondition_4) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (pl : ℕ → ι) (N : ℝ)
    {i j : Fin s} (h : j ≤ i) :
    submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl)
        (submoduleSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n j) ≤
      submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl)
          (submoduleSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  submoduleDepBound_9 hloc (subgroupInclusion h) (fun l hl => valuesValuationBound (inrInl_29 z ρ pl h l hl))

theorem submoduleDepValues (hspanImpl : PrimeDepCondition_8 CardNatAbsCondition.normLePow) (hL : toAffinePoint_2 ι κ Unit n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → WittVectorSubfieldCarrier p} {ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)} (pl : ℕ → ι)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) (hp : CardNatAbsCondition.sz k < p) {N : ℝ}
    (hN : (CardNatAbsCondition.sz k : ℝ) ≤ N)
    (i : Fin s) :
    submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl)
        (singleIdentityLeD (ι := ι) (φ := Unit) (k := k) κ n i) ≤
      submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl)
          (submoduleSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < CardNatAbsCondition.sz k := by exact_mod_cast
                                           (show 0 < CardNatAbsCondition.sz k by have := CardNatAbsCondition.factorialBound k; omega)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have hspecInProof : CardNatAbsCondition.normLePow (Fintype.card ι) n (intermediateFieldInProof_7 k s) < p := lt_trans hL.normLePow hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((intermediateFieldInProof_7 k s : ℕ) : ℝ) * (intermediateFieldInProof_2 k s * N) := by
    have h0 : (k : ℝ) / intermediateFieldInProof_2 k s ≤ intermediateFieldInProof_7 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  set e := Fintype.equivFin ι
  have hdegImpl : ∀ l, (subgroupMvPolynomial_2 e ρ pl i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
    · simp only [subgroupMvPolynomial_2, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · simp only [subgroupMvPolynomial_2, totalDegree_X]; exact hk
    · simp only [subgroupMvPolynomial_2]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [subgroupMvPolynomial_2]
  intro q hq
  change (q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) ∈ submoduleDep_4 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p)
    (valuesInProof (s := s) (k := k) n z ρ pl (.inr (.inl i))) (valuationLtOne_2 (subgroupInProof_10 κ i)) (intermediateFieldInProof_2 k s * N)
  have hQ : (q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) ∈ submoduleDep p (subgroupInProof_11 ι κ Unit n s)
      (ResidueGeometry.PrimeFieldClosure p) 1 N :=
    depIffSupport.2 fun a ha => (depIffSupport_4.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ,
      (∀ a, 0 ≤ ω a ∧ ω a ≤ CardNatAbsCondition.normLePow (Fintype.card ι) n (intermediateFieldInProof_7 k s)) →
      (q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) ∈ submoduleDep_4 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p)
        (Pt.valuationBound_3 (fun l => n - subgroupInProof_11 ι κ Unit n s l) fun l =>
            eval (fun a => ((ω a : ℤ) : WittVectorSubfieldCarrier p)) (subgroupMvPolynomial_2 e ρ pl i l))
        (valuationLtOne_2 (subgroupInProof_10 κ i)) (intermediateFieldInProof_2 k s * N + intermediateFieldInProof_2 k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (resultantIffRoots ι n s k + 1) := fun m =>
      ⟨(ω (e m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (traceEnd ι n s k + 1) := traceEnd_2 g₀
    have hg : ∀ a, ((ω a : ℤ) : WittVectorSubfieldCarrier p) = ((g (e.symm a) : ℕ) : WittVectorSubfieldCarrier p) := by
      intro a
      have h0 : ((g (e.symm a) : ℕ) : ℤ) = ω a := by
        conv_rhs => rw [← e.apply_symm_apply a]
        exact Int.toNat_of_nonneg (hω _).1
      rw [← h0, Int.cast_natCast]
    have logHeightLeFinrank : (fun l => eval (fun a => ((ω a : ℤ) : WittVectorSubfieldCarrier p)) (subgroupMvPolynomial_2 e ρ pl i l)) =
        elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) := by
      funext l
      simp only [hg]
      exact evalIdentity_162 e z ρ pl i g l
    rw [logHeightLeFinrank]
    unfold singleIdentityLeD at hq
    have hmem := submoduleDepBound_11 (p := p) (dep := subgroupInProof_11 ι κ Unit n s) (N := N)
      (y := valuesInProof (s := s) (k := k) n z ρ pl) (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) ∈ submoduleDep_4 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p)
      (valuesInProof (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))) (valuationLtOne_2 (subgroupInProof_10 κ i))
          (2 * intermediateFieldInProof_2 k s * N) at hmem
    rwa [show 2 * intermediateFieldInProof_2 k s * N = intermediateFieldInProof_2 k s * N + intermediateFieldInProof_2 k s * N by ring] at hmem
  have key := hspanImpl (Fintype.card ι) n (intermediateFieldInProof_7 k s) p hspecInProof (subgroupInProof ι κ Unit s) (subgroupInProof_11 ι κ Unit n s)
    (subgroupMvPolynomial_2 e ρ pl i) k (subgroupInProof_10 κ i) N (intermediateFieldInProof_2 k s * N) (intermediateFieldInProof_2 k s * N) q (addBound_32 hn) hdegImpl
    (mul_pos hθ hNpos) hM hQ hgr (fun a => z (e.symm a))
  have hEvalIdentity_14 : (fun l => eval (fun a => z (e.symm a)) (subgroupMvPolynomial_2 e ρ pl i l)) =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) :=
    funext (evalIdentity_160 e pl i fun c => (hρ c).2)
  rw [hEvalIdentity_14] at key
  exact key

end main

section valueEqZero_23

def mvPolynomialInProof_82 (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * eCImpl k)

def lenInProof_5 (k s : ℕ) : ℝ := 1 / ((CardNatAbsCondition.sz k : ℝ) * (mvPolynomialBound k s 1 * eCImpl k))

theorem valuePos_28 {k : ℕ} (hk : 1 ≤ k) : 0 < eCImpl k := by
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

theorem valuePos_24 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < mvPolynomialBound k s j := by
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvPolynomialBound
  simp only [hj, ↓reduceIte]
  apply mul_pos
  · unfold mvPolynomialGt
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hk0Impl))
  · exact pow_pos (div_pos (valuePos_28 hk) (pow_pos hk0Impl 2)) _

theorem unfoldIfNegLe {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : mvPolynomialBound k s 1 ≤ mvPolynomialBound k s j := by
  unfold mvPolynomialBound
  simp only [one_ne_zero, show j ≠ 0 by omega, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (by unfold mvPolynomialGt; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (valuePos_28 hk).le (sq_nonneg _)) (powLeOne hk) (by omega)

end valueEqZero_23

end CardPrimeCondition_4

open CardPrimeCondition_4 in
theorem hspanValuePos : CardPrimeCondition_4 := by
  intro h1 hloc hspanImpl ι κ _ _ n s k hι hκ hn hnk hL p _ z ρ pl x N dp dq hρ hp hN hPowBound_4 hdpImpl hMatrixBound hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := valuePos_28 hk
  have hc1 : 0 < mvPolynomialBound k s 1 := valuePos_24 hk one_ne_zero
  have hR0Impl : (0 : ℝ) < CardNatAbsCondition.sz k := by exact_mod_cast
                                                (show 0 < CardNatAbsCondition.sz k by have := CardNatAbsCondition.factorialBound k; omega)
  have hA : 0 ≤ mvPolynomialInProof_82 k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ lenInProof_5 k s := (one_div_pos.2 (mul_pos hR0Impl (mul_pos hc1 he))).le
  set Y := valuesInProof (s := s) (k := k) n z ρ pl
  have hInrIdentity_19 : ∀ (i : Fin s) (f : Unit), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) =
      dq i f := by
    intro i f
    cases f
    exact hdpImpl i
  let r : ℕ → ℝ := fun j =>
    if h : j < s then evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N Y (submoduleSubgroup_2 κ n ⟨j, h⟩) (subgroupElim κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N Y (submoduleSubgroup_2 κ n i) (subgroupElim κ n x i) :=
    fun i => by simp only [r, i.2, ↓reduceDIte]
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact depNonneg_3 h1 _ _
    · exact le_rfl
  have hSYImpl : ∀ i : Fin s, evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N Y (submoduleSubgroup_2 κ n i) (natAddZeta κ n) = 0 :=
    fun i => depEqZero_11 h1 (submoduleDepValues_2 hloc z ρ pl N i)
  have extInProof_4 : ∀ i j : Fin s, j ≤ i → evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N Y (submoduleSubgroup_2 κ n i) (submoduleSubgroup_2 κ n j) = 0 :=
    fun i j h => depEqZero_11 h1 (submoduleDepValues_3 hloc z ρ pl N h)
  have hSLeSubmoduleCompletion : ∀ i : Fin s, evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N Y (submoduleSubgroup_2 κ n i) (singleIdentityLeD κ n i) = 0 :=
    fun i => depEqZero_11 h1 (submoduleDepValues hspanImpl hL hk hn pl hρ hp hN i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N Y (submoduleSubgroup_2 κ n i) (subgroupElim_3 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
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
      rw [subgroupElim_3]
      simp only [hjs, ↓reduceDIte]
      rw [Finset.sum_range_succ]
      refine (depBound_18 h1 _ _ _).trans ?_
      have h2' := depBound_19 (p := p) (dep := subgroupInProof_11 ι κ Unit n s) (N := N) (y := Y) h1
          (submoduleSubgroup_2 κ n i)
        (submoduleSubgroup_2 κ n ⟨j, hjs⟩) (subgroupElim κ n x ⟨j, hjs⟩)
      rw [extInProof_4 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have hstepImpl : ∀ i : Fin s, r i ≤ mvPolynomialInProof_82 k * ∑ j ∈ Finset.range i, r j + lenInProof_5 k s := by
    intro i
    rw [hrj i]
    have hD : evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N Y (submoduleSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleIdentityLeD κ n i ⊓ natAddZeta κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (depBound_18 h1 _ _ _).trans ?_
      rw [hSYImpl i, add_zero]
      refine (depBound_18 h1 _ _ _).trans ?_
      rw [hSLeSubmoduleCompletion i, add_zero]
      exact hpre i i le_rfl
    have hD0 := depNonneg_3 (p := p) (dep := subgroupInProof_11 ι κ Unit n s) (N := N) (y := Y) h1 (submoduleSubgroup_2 κ n i)
      (subgroupElim_3 κ n x i ⊓ singleIdentityLeD κ n i ⊓ natAddZeta κ n)
    have hClosedBallMembership := depNonneg_3 (p := p) (dep := subgroupInProof_11 ι κ Unit n s) (N := N) (y := Y) h1 (submoduleSubgroup_2 κ n i)
        (subgroupElim κ n x i)
    have hmem : subgroupElim_4 κ n x i (subgroupElim_3 κ n x i) ∈ (subgroupElim_2 ι κ Unit n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).pl.map fun f =>
        dp (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) := by
      simp only [subgroupElim_4, List.map_map, Function.comp_def, hInrIdentity_19]
      exact univIdentity_6 _ _
    have hrule : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) - intermediateFieldInProof_14 k s (i + 1) (subEvalIdentity x i)) *
          evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N Y (submoduleSubgroup_2 κ n i) (subgroupElim κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) *
          evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N Y (submoduleSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleIdentityLeD κ n i ⊓ natAddZeta κ n) + 1 /
              (CardNatAbsCondition.sz k : ℝ) := by
      have h := sumLeRel (len := evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N Y)
          (o := (.inl () : elimInProof_6 ι s (traceEnd ι n s k)))
        (dp := dp) (e := 1 / (CardNatAbsCondition.sz k : ℝ))
        (D := evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N Y (submoduleSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleIdentityLeD κ n i ⊓ natAddZeta κ n))
            (hR _ hmem)
        (fun f hf => by obtain ⟨pairIdentity, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨pairIdentity, -, rfl⟩ := List.mem_map.1 hf
          exact depEqZero_11 h1 (submoduleDepBound_9 hloc
              (Finset.singleton_subset_iff.2 (inrMemSubgroup i i pairIdentity))
            (fun l _ => rfl)))
      rw [hsum] at h
      exact h
    have hXInProof_2 := hMatrixBound.2.2 i
    have hc : mvPolynomialBound k s 1 ≤ mvPolynomialBound k s (i + 1) := unfoldIfNegLe hk (by omega)
    have hcpos : 0 < mvPolynomialBound k s (i + 1) := valuePos_24 hk (by omega)
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)
    set X := evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N Y (submoduleSubgroup_2 κ n i) (subgroupElim κ n x i)
    set D := evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N Y (submoduleSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleIdentityLeD κ n i ⊓ natAddZeta κ n)
    set subringInProof_5 := ∑ j ∈ Finset.range i, r j
    set c := mvPolynomialBound k s (i + 1)
    have h3 : c * eCImpl k * X ≤ c * (k : ℝ) ^ 2 / 3 * subringInProof_5 + 1 / (CardNatAbsCondition.sz k : ℝ) := by
      have h4 : c * eCImpl k * X ≤ (S0 - intermediateFieldInProof_14 k s (i + 1) (subEvalIdentity x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith [hMatrixBound.2.1 i]) hClosedBallMembership
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * subringInProof_5 :=
          mul_le_mul hXInProof_2 hD hD0 (div_nonneg (mul_nonneg hcpos.le (sq_nonneg _)) (by norm_num))
      linarith
    have hce : 0 < c * eCImpl k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * eCImpl k * (mvPolynomialInProof_82 k * subringInProof_5 + lenInProof_5 k s) =
        c * (k : ℝ) ^ 2 / 3 * subringInProof_5 + c / ((CardNatAbsCondition.sz k : ℝ) * mvPolynomialBound k s 1) := by
      have heImpl : eCImpl k ≠ 0 := he.ne'
      have hOneLeC_3 : mvPolynomialBound k s 1 ≠ 0 := hc1.ne'
      have hR' : (CardNatAbsCondition.sz k : ℝ) ≠ 0 := hR0Impl.ne'
      unfold mvPolynomialInProof_82 lenInProof_5
      field_simp
    have e2 : 1 / (CardNatAbsCondition.sz k : ℝ) ≤ c / ((CardNatAbsCondition.sz k : ℝ) * mvPolynomialBound k s 1) := by
      rw [div_le_div_iff₀ hR0Impl (mul_pos hR0Impl hc1)]
      nlinarith
    rw [e1]
    linarith
  have hExpIdentity_4 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + lenInProof_5 k s ≤
      (mvPolynomialInProof_82 k + 2) ^ j * lenInProof_5 k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ mvPolynomialInProof_82 k * ∑ j' ∈ Finset.range j, r j' + lenInProof_5 k s := hstepImpl ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega))
          (by linarith : (0 : ℝ) ≤ mvPolynomialInProof_82 k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := hstepImpl i
  have h6Impl := hExpIdentity_4 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left h6Impl (by linarith : (0 : ℝ) ≤ mvPolynomialInProof_82 k + 2)
  have bInProof_3 : arithmeticConstantTuple k s i / (CardNatAbsCondition.sz k : ℝ) = (mvPolynomialInProof_82 k + 2) ^ ((i : ℕ) + 1) * lenInProof_5 k s := by
    unfold arithmeticConstantTuple mvPolynomialInProof_82 lenInProof_5
    rw [mul_one_div, div_div]
    ring
  rw [bInProof_3, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]

end Arithmetic.ConstantTuple.RuleSystem.Over
