module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.DepShift

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A E : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] [Ring E] [Algebra K E]

def evalEqZero_3 {t : ProjectiveVarietiesCondition dep →₀ E} (ht : SubmoduleFinrankBoundCondition p K t) (f : A →ₐ[K] E) : FamImpl K A (ι → ℕ) where
  G S := (iteratedPreimage p K t S).comap f.toLinearMap
  mono h := Submodule.comap_mono (Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩)
  one h := Submodule.subset_span ⟨0, by rwa [depEqZero], by simp [ht.zero]⟩
  mul h x y hx hy := by simpa using ht.mulMemIteratedPreimage h hx hy

theorem iteratedPreimageIff {t : ProjectiveVarietiesCondition dep →₀ E} (ht : SubmoduleFinrankBoundCondition p K t) {f : A →ₐ[K] E} {S : (ι → ℕ) → Prop} {x : A} :
    x ∈ (evalEqZero_3 ht f).G S ↔ f x ∈ iteratedPreimage p K t S := Iff.rfl
variable [CharP K p] {D : ℕ} {t : ProjectiveVarietiesCondition (elimInrDep dep) →₀ E} {f : A →ₐ[K] E}

theorem rangeIdentity (hc : WittVectorRangeCoeffToZModData p c) (ht : SubmoduleFinrankBoundCondition p K t)
    (hCutEqMin : ∀ I (β : elimInr dep), p ^ (D + β.1.2 + 1) ≤ mapDomainEqDegree p I β → t I = 0) (hf : Function.Injective f)
    {T : idealMvPowerSeries A (elimInrDep dep)} (hT : DepConstantCoeffDepData p T) (hcoeff : ∀ I, f (T.coeff I) = t I)
    (hvalImpl : ∀ y : Pt p (elimInr dep) K,
      f (ev A (elimInrDep dep) (Pt.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, FamElimInrDepNilData p (evalEqZero_3 ht f) D n ∧ (∀ β : elimInr dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ z : elimInr dep → ℤ, val t (wittVector_2 p K z) =
        f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff_3 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  have hp := valueEqZero_53 (p := p) K (A := A)
  obtain ⟨M, hM, hT0Impl⟩ := ptsLeEval (p := p) T
  obtain ⟨n, hn, hnil, e⟩ := DepConstantCoeffDepData.appIdentity_2 hc K hT (D + M) fun I β h =>
    hT0Impl I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left _ _)).trans h)
  refine ⟨n, _, ⟨fun β i => ?_, hnil, fun β x hx => hf ?_⟩, fun β => Nat.add_le_add_left (hM β) D,
    fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : _ ≤ (evalEqZero_3 ht f).G (· = Pi.single β (p ^ i))) (hn β i)
    rintro _ ⟨I, hI, rfl⟩
    exact Submodule.subset_span ⟨I, hI, hcoeff I⟩
  · rw [map_zero, ← Submodule.mem_bot K]
    refine (Submodule.span_le.2 ?_ : iteratedPreimage p K t _ ≤ ⊥) ((iteratedPreimageIff ht).1 hx)
    rintro _ ⟨I, hI, rfl⟩
    exact hCutEqMin I β hI
  · rw [← hvalImpl, show Pt.map (algebraMap K A) (wittVector_2 p K z) = wittVector_2 p A z from
      funext fun l => map_intCast (WittVector.map _) _, e]
    simp only [map_prod, depIdentity_16 hp]
    rfl
omit [CharP K p] in
theorem submoduleSpanLeMem_2 {ht : SubmoduleFinrankBoundCondition p K t} {S : ProjectiveVarietiesCondition dep → Prop} {x : A}
    (hx : x ∈ ((evalEqZero_3 ht f).comapSubmodule (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, submoduleInProof_196 p K D t s := by
  refine (Submodule.span_le.2 ?_ : iteratedPreimage p K t _ ≤ _) ((iteratedPreimageIff ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, e⟩, rfl⟩
  exact (le_iSup₂ (f := fun s _ => submoduleInProof_196 p K D t s) s hs)
    (Submodule.subset_span ⟨I, congrFun e, rfl⟩)
theorem liftGt_3 (hc : WittVectorRangeCoeffToZModData p c) {ht : SubmoduleFinrankBoundCondition p K t} {n : elimInr dep → ℕ → A}
    (h : FamElimInrDepNilData p (evalEqZero_3 ht f) D n) {M' : ℕ} {ν : ι → ℕ → A} (g : SubalgebraCarrier p c (evalEqZero_3 ht f) D n M' ν) {M : ℕ}
    (hM : ∀ β : elimInr dep, D + β.1.2 + 1 ≤ M)
    (hvalImpl : ∀ z : elimInr dep → ℤ, val t (wittVector_2 p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff_3 c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (depInProof_23 p dep c K) (f.comp (aeval fun β : elimInr dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) := by
  refine ⟨fun β => ?_, fun a L hL hL' => ?_, fun z => ?_, fun β => ?_⟩
  · refine (iteratedPreimageIff ht).1 ((evalEqZero_3 ht f).mono (fun w ⟨s, hs, e⟩ β' => by subst hs e; simp [shift])
      (h.addMemComapSubmodule β 0))
  · have e1 : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      simp only [← Finset.eq_univ_of_forall fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map, Function.comp_def, map_pow]
    rw [e1, AlgHom.comp_apply, aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← map_sub]
    exact submoduleSpanLeMem_2 (g.lead h hc a)
  · refine ⟨f (∏ β, rangeWittVector p c D n β (z β.1.1)), (iteratedPreimageIff ht).1 ((evalEqZero_3 ht f).mono (fun w hw β => by
        simpa [Finset.sum_apply, Pi.single_apply] using hw β)
      ((evalEqZero_3 ht f).prodMemDep_2 (R := fun a w : elimInr dep → ℕ => w ≤ a) ⟨le_rfl, fun _ _ _ _ => add_le_add⟩
        Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2))) fun β _ =>
          (evalEqZero_3 ht f).mono (fun w hw => Pi.le_def.2 fun β' => by
            rcases eq_or_ne β' β with rfl | hb <;> simp [hw.1, hw.2 _, *])
            (h.powDistinct_3 hc β (z β.1.1)))), ?_⟩
    rw [AlgHom.comp_apply, depInProof_23, map_prod, hvalImpl, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h.rangeIdentity_47 hc β (z β.1.1) (hM β), ← map_sub]
    convert (iteratedPreimageIff ht).1 (g.valuationIdentity_4 h hc z) using 5
    exact (rangeCoeffIdentity c _ (aeval (R := K) fun β : elimInr dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)).toRingHom
      _ _).trans (by simp [wittVector_2])
  · obtain ⟨q, hq0Impl, hq⟩ := h.coeffEqRange_5 hc β
    refine ⟨f (rangeWittVector p c D n β ((p : ℤ) ^ β.1.2)), (iteratedPreimageIff ht).1 (h.powDistinct_3 hc β _), q, hq0Impl, ?_⟩
    rw [hvalImpl, ← map_mul, Finset.prod_eq_single β, Pi.single_eq_same, h.rangeIdentity_47 hc β _ (hM β),
      hq, ← Polynomial.aeval_algHom_apply, map_pow]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, Int.cast_zero]
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun k _ => ?_
      rw [WittVector.zero_coeff, zero_mul, Finset.sum_eq_single 0, pow_zero, mul_one, hc.zero,
        Nat.cast_one]
      · exact fun j _ hj => by rw [zero_pow hj, mul_zero]
      · simp [pow_pos (Fact.out : p.Prime).pos]
    · exact fun h => absurd (Finset.mem_univ β) h
end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory
