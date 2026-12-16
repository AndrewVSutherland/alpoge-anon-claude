import P.FunctionFieldValuations.GaussValuationExtensions.ResidueFieldSmulMem

noncomputable section
namespace Arithmetic.FunctionFieldValuations.AboveAdjoinSimpleTheory
open AlgebraicFunctionFields.V Polynomial IntermediateField IsLocalRing Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem algebraMapEqQ {W : ValuationSubring K} {q : K[X]} (hq : ∀ n, q.coeff n ∈ W) :
    ∃ P : W[X], P.map (algebraMap W K) = q :=
  (mem_lifts q).1 ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hq n⟩, rfl⟩)

theorem mapSubAddSubgroupClass (f : L) {x y : L} {p q : K[X]} (hp : TraceAevalCondition f x p) (hq : TraceAevalCondition f y q) :
    TraceAevalCondition f (x - y) (p - q) := by
  rw [TraceAevalCondition, map_sub, AddSubgroupClass.coe_sub, hp, hq, map_sub]

def toFunMapAdd_11 (W : ValuationSubring K) (f : L) : L →ₗ[W] L where
  toFun x := f * x
  map_add' := mul_add f
  map_smul' c x := by change f * ((c : K) • x) = (c : K) • (f * x); rw [mul_smul_comm]

theorem mulIdentity_945 (W : ValuationSubring K) (f x : L) : toFunMapAdd_11 W f x = f * x := rfl

theorem arithmeticEq_32 {W : ValuationSubring K} {a : K} (ha : a ∈ W) (x : L) : (⟨a, ha⟩ : W) • x = a • x := rfl

theorem toSubringInProof_3 (W : ValuationSubring K) {r : ℕ} (e : Fin r → L) (j : Fin r) : OfEquivEquivCondition W.toSubring e (e j) := by
  classical
  exact ⟨Pi.single j 1, fun i => by by_cases hij : i = j <;> simp [hij], by simp [Pi.single_apply]⟩

theorem hspanSubmodule_6 {W : ValuationSubring K} {r : ℕ} {e : Fin r → L} {S : Submodule W L}
    (he : ∀ x, OfEquivEquivCondition W.toSubring e x ↔ x ∈ S) : S.FG := by
  have hspanImpl : S = Submodule.span W (Set.range e) := by
    refine le_antisymm (fun x hx => ?_)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (he _).1 (toSubringInProof_3 W e j)))
    obtain ⟨a, ha, hx⟩ := (he x).2 hx
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← arithmeticEq_32 (W := W) (ha j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [hspanImpl]
  exact Submodule.fg_span (Set.finite_range e)

theorem wMemMaximalIdeal {W : ValuationSubring K} {f : L} {r : ℕ} {e : Fin r → L} {S : Submodule W L}
    (he : ∀ x, OfEquivEquivCondition W.toSubring e x ↔ x ∈ S) (hS : ∀ x ∈ S, ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V)
    (hli : LinearIndependent (ResidueField W) (fun i (V : isReducedCompleteOrthogonal W f) => V.1.polynomialIdentity (e i)))
    {w : L} (hw : w ∈ S) (h0 : ∀ V ∈ isReducedCompleteOrthogonal W f, V.polynomialIdentity w = 0) : w ∈ maximalIdeal W • S := by
  have triMapIntCastEq : ∀ j, e j ∈ S := fun j => (he _).1 (toSubringInProof_3 W e j)
  obtain ⟨a, ha, hwa⟩ := (he w).2 hw
  have ha' : ∀ j, a j ∈ W := ha
  have ha0 : ∀ j, residue W ⟨a j, ha' j⟩ = 0 := by
    refine Fintype.linearIndependent_iff.1 hli (fun j => residue W ⟨a j, ha' j⟩) ?_
    funext V
    rw [Finset.sum_apply, Pi.zero_apply, ← h0 V.1 V.2, hwa]
    have hmem : ∀ j ∈ Finset.univ, a j • e j ∈ V.1.V := fun j _ => by
      rw [Algebra.smul_def]; exact mul_mem ((V.1.above (a j)).2 (ha' j)) (hS _ (triMapIntCastEq j) V.1 V.2)
    rw [(polynomialIdentityEqIsLocalRing V.1 _ _ hmem).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hej := hS _ (triMapIntCastEq j) V.1 V.2
    rw [Pi.smul_apply, Algebra.smul_def (a j), V.1.polynomialIdentityIdentity ((V.1.above (a j)).2 (ha' j)) hej]
    rw [show algebraMap K L (a j) = algebraMap K L ((⟨a j, ha' j⟩ : W) : K) from rfl, V.1.polynomialIdentityEqAlgebraMap,
      ← Algebra.smul_def]
  rw [hwa]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← arithmeticEq_32 (W := W) (ha' j)]
  exact Submodule.smul_mem_smul ((residue_eq_zero_iff _).1 (ha0 j)) (triMapIntCastEq j)

theorem sLeN {W : ValuationSubring K} {f : L} {r : ℕ} {e : Fin r → L} {S N : Submodule W L}
    (he : ∀ x, OfEquivEquivCondition W.toSubring e x ↔ x ∈ S) (hS : ∀ x ∈ S, ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V)
    (hli : LinearIndependent (ResidueField W) (fun i (V : isReducedCompleteOrthogonal W f) => V.1.polynomialIdentity (e i)))
    (hN : ∀ x ∈ S, ∃ y ∈ N, x - y ∈ S ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, V.polynomialIdentity (x - y) = 0) : S ≤ N := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal W) (hspanSubmodule_6 he)
    (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge fun x hx => ?_
  obtain ⟨y, hy, h1, h2⟩ := hN x hx
  have ex : x = y + (x - y) := by ring
  rw [ex]
  exact Submodule.add_mem_sup hy (wMemMaximalIdeal he hS hli h1 h2)

theorem algebraMapEqZero_45 {W : ValuationSubring K} {f : L} {d : ℕ} (β : Fin d → L) {x y z : L} {P Pa PbImpl : Fin d → W[X]}
    (hP : ∀ a, TraceAevalCondition f (x * β a) ((P a).map (algebraMap W K)))
    (hPa : ∀ a, TraceAevalCondition f (y * β a) ((Pa a).map (algebraMap W K)))
    (hPb : ∀ a, TraceAevalCondition f (z * β a) ((PbImpl a).map (algebraMap W K)))
    (hdec : ∀ a, (P a).map (residue W) = (Pa a).map (residue W) + X * (PbImpl a).map (residue W)) :
    ∃ q : Fin d → W[X], (∀ a, TraceAevalCondition f ((x - (y + f * z)) * β a) ((q a).map (algebraMap W K))) ∧
      ∀ a, (q a).map (residue W) = 0 := by
  refine ⟨fun a => P a - (Pa a + X * PbImpl a), fun a => ?_, fun a => ?_⟩
  · have e : (x - (y + f * z)) * β a = x * β a - (y * β a + f * (z * β a)) := by ring
    rw [e]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    exact mapSubAddSubgroupClass f (hP a) (mapAddIntermediateField f (hPa a) (adjoinSimpleGen_3 f (hPb a)))
  · simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    rw [hdec a, sub_self]

theorem coeffIff {W : ValuationSubring K} {f : L} {d : ℕ} {β : Basis (Fin d) K⟮f⟯ L} {n : ℕ} {v} :
    v ∈ T W f β n ↔ ∃ x ∈ submoduleInProof_106 W f n, ∃ P : Fin d → W[X],
      (∀ a, TraceAevalCondition f (x * β a) ((P a).map (algebraMap W K))) ∧ v = fun a => (P a).map (residue W) := Iff.rfl

theorem approx [IsAlgClosed K] [submoduleInProof_4 K L] {W : ValuationSubring K} {f : L} {d : ℕ} (β : Basis (Fin d) K⟮f⟯ L)
    (pairIdentity : f ≠ 0) (hfc : ∀ V ∈ isReducedCompleteOrthogonal W f, f ∈ V.V) {n : ℕ}
    (hz : ∀ w, (∀ V ∈ isReducedCompleteOrthogonal W f, w ∈ V.V) → ∀ q : Fin d → W[X],
      (∀ a, TraceAevalCondition f (w * β a) ((q a).map (algebraMap W K))) → (∀ a, (q a).map (residue W) = 0) →
        ∀ V ∈ isReducedCompleteOrthogonal W f, V.polynomialIdentity w = 0)
    (hT : ∀ v ∈ T W f β (n + 1), ∃ a ∈ T W f β n, ∃ b ∈ T W f β n, v = a + (X : (ResidueField W)[X]) • b)
    {x : L} (hx : x ∈ submoduleInProof_106 W f (n + 1)) (hl : ∀ a, ∃ P : W[X], TraceAevalCondition f (x * β a) (P.map (algebraMap W K))) :
    ∃ y ∈ submoduleInProof_106 W f n ⊔ (submoduleInProof_106 W f n).map (toFunMapAdd_11 W f), x - y ∈ submoduleInProof_106 W f (n + 1) ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, V.polynomialIdentity (x - y) = 0 := by
  choose P hP using hl
  obtain ⟨u, hu, v, hvImpl, hdec⟩ := hT _ (coeffIff.2 ⟨x, hx, P, hP, rfl⟩)
  obtain ⟨y, hy, Pa, hPa, euImpl⟩ := coeffIff.1 hu
  obtain ⟨z, hz', PbImpl, hPb, ev⟩ := coeffIff.1 hvImpl
  have bIdentity_56 : ∀ a, (P a).map (residue W) = (Pa a).map (residue W) + X * (PbImpl a).map (residue W) := fun a => by
    have := congrFun hdec a
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, euImpl, ev] at this
    exact this
  obtain ⟨q, hq, hq0Impl⟩ := algebraMapEqZero_45 β hP hPa hPb bIdentity_56
  have hw : x - (y + f * z) ∈ submoduleInProof_106 W f (n + 1) :=
    sub_mem hx (add_mem (submoduleBound_39 W f pairIdentity hy) (mulMemSubmodule_10 W f pairIdentity hfc hz'))
  refine ⟨y + f * z, Submodule.add_mem_sup hy ?_, hw, hz _ ((submoduleIff_35 W f).1 hw).2 q hq hq0Impl⟩
  exact Submodule.mem_map.2 ⟨z, hz', mulIdentity_945 W f z⟩

theorem monoMemSubmodule {A : Subring L} (G : Submodule A L) {c x : L} (hc : c ∈ A) (hx : x ∈ G) : c * x ∈ G :=
  G.smul_mem ⟨c, hc⟩ hx

theorem hmonoMonotoneNatOfLeSuccMem {W : ValuationSubring K} {f : L} (S : ℕ → Submodule W L) (mono : ∀ n, S n ≤ S (n + 1)) {n₀ : ℕ}
    (step : ∀ n, n₀ ≤ n → S (n + 1) ≤ S n ⊔ (S n).map (toFunMapAdd_11 W f)) {r : ℕ} {e : Fin r → L}
    (he : ∀ x ∈ S n₀, OfEquivEquivCondition W.toSubring e x) (G : Submodule (gen W.toSubring {f}) L) (hG : ∀ j, e j ∈ G) :
    ∀ m, ∀ x ∈ S m, x ∈ G := by
  have hmono : ∀ {m n : ℕ}, m ≤ n → S m ≤ S n := fun hmn => monotone_nat_of_le_succ mono hmn
  have base : ∀ x ∈ S n₀, x ∈ G := fun x hx => by
    obtain ⟨a, ha, hx⟩ := he x hx
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Algebra.smul_def]
    exact monoMemSubmodule G (algebraMapMemGen (ha j)) (hG j)
  intro m
  induction m with
  | zero => exact fun x hx => base x (hmono (Nat.zero_le _) hx)
  | succ m ih =>
    intro x hx
    by_cases hm : m + 1 ≤ n₀
    · exact base x (hmono hm hx)
    · obtain ⟨y, hy, z, hz, e1⟩ := Submodule.mem_sup.1 (step m (by omega) hx)
      obtain ⟨z', hz', e2⟩ := Submodule.mem_map.1 hz
      rw [← e1, ← e2, mulIdentity_945]
      exact G.add_mem (ih y hy) (monoMemSubmodule G (genMembership (Set.mem_singleton f)) (ih z' hz'))

end Arithmetic.FunctionFieldValuations.AboveAdjoinSimpleTheory
