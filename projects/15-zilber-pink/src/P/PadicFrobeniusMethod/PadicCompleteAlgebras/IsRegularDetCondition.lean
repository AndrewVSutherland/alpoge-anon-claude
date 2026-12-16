import P.PadicFrobeniusMethod.PadicCompleteAlgebras.IdealSpan
import P.PadicFrobeniusMethod.WeightSupportedMatrices.StdSubmonoid

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.ToIsHausdorffIsRegularTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices adjoinFiniteDimensional
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V T : PadEtaleLamMvPolynomialMvPowerData p W m}
  {β : A →+* B}

theorem subtypeEqIdeal (s : IsSaturatedImpl p β) (q : (idealValuationSubring p B).IsPrime) : (idealValuationSubring p A).IsPrime :=
  (le_antisymm (fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))) (PureShimura.FrobeniusLifts.atomBound β) : (idealValuationSubring p B).comap β = idealValuationSubring p A) ▸ q.comap β
theorem existsInjectiveIdealSpan (el : IdealIsAdicCompleteCondition) (hp : p.Prime) {η : R →+* S} (k : IsRegularIsAdicCompleteCondition p S) (etaleLam : EtaleIdealCondition p η) (s : IsSaturatedImpl p β) (a : IsAdicComplete (idealValuationSubring p A) A)
    (b : IsAdicComplete (idealValuationSubring p B) B) {x : R →+* A} {F : S →+* B} (e : F.comp η = β.comp x)
    (h : ∀ v, ∃ u, mk (idealValuationSubring p B) (F v) = mk _ (β u)) : ∃ f : S →+* A, f.comp η = x ∧ β.comp f = F := by
  obtain ⟨g, hg⟩ := cardEqAlgebraMap s ((mk _).comp F) h
  have i : Function.Injective (idealSpan_2 (p := p) β) :=
    Ideal.quotientMap_injective' fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))
  obtain ⟨f, ⟨rfl, f2⟩, -⟩ := el p R S A η hp k etaleLam _ a (mem_span_singleton_self _) x g
    (RingHom.ext fun r => i ((DFunLike.congr_fun hg _).trans (congrArg (mk _) (DFunLike.congr_fun e r))))
  exact ⟨f, f2, (el p R S B η hp k etaleLam _ b (mem_span_singleton_self _) (β.comp x) ((mk _).comp F) (congrArg (mk _).comp e)).unique
    ⟨RingHom.ext (DFunLike.congr_fun hg), congrArg β.comp f2⟩ ⟨rfl, e⟩⟩
theorem aevalInProof_4 {τ π l} (a : MvPolynomialIsHomogeneousCondition U T τ) (b : MvPolynomialIsHomogeneousCondition U V π) (e : RingHom.comp l τ = π) : MvPolynomialIsHomogeneousCondition T V l :=
  ⟨(a.jjImpl l).symm.trans (e ▸ b.1), fun i => by rw [← a.2, ← b.2, ← e]; rfl⟩
theorem uniformPoints_5 {π : U.S →+* V.S} {z s u} (k : u ∈ s) : submoduleInProof_12 π z s → submoduleInProof_12 π z {u} := fun ⟨B, Q, _, _, θ, r, β, F, a, b, c, d, h⟩ =>
  ⟨B, Q, _, _, θ, r, β, F, a, b, c, d, fun _ e => e ▸ h u k⟩
theorem inlEqOne {n : ℕ} {x x' : R →+* A} {u u' : Fin n → R} (h : (p : R) ∣ ∑ l, u l * u' l - 1) (d : ∀ r, (p : A) ∣ x r - x' r) :
    (p : A) ∣ ∑ l, x (u l) * x' (u' l) - 1 := by
  convert dvd_sub (mapDvdIsSaturatedDvd x h) (Finset.dvd_sum (s := Finset.univ) fun l _ => (d (u' l)).mul_left (x (u l))) using 1
  simp only [map_sub, map_sum, map_mul, map_one, mul_sub, Finset.sum_sub_distrib]
  ring
theorem evalEqFderiv (w : valuationSubringInProof_5 p W) (el : IdealIsAdicCompleteCondition) (ex : SubmonoidSubmoduleCondition) (toAffinePoint : PrimeMatrixCondition) (e1 : ProdSymCondition) (e3Impl : IsHausdorffCondition) (zMod_11 : NontrivialIsSaturatedCondition) {π} (a : MvPolynomialIsHomogeneousCondition U V π) (d : U.TrdegOverCondition) (y : R →+* V.S)
    {ι : Type} [Fintype ι] (c : ι → R) {C : Subring (R ⧸ idealValuationSubring p R)} (etaleLam : C.subtype.Etale)
    (le : C ≤ .closure (Set.range fun i => mk _ (c i))) (s : IsSaturatedImpl p β) (caImpl : IsAdicComplete (idealValuationSubring p A) A)
    (cbImpl : IsAdicComplete (idealValuationSubring p B) B) [Nontrivial B] (q : (idealValuationSubring p A).IsPrime) {f : U.S →+* A} {F : V.S →+* B} (e : F.comp π = β.comp f)
    (h : ∀ r, ∃ u, (p : B) ∣ F (y r) - β u) (k : ∀ i, ∃ t r, IsUnit (f t) ∧ (p : V.S) ∣ π t * y (c i) - π r) :
    ∃ (U' V' : PadEtaleLamMvPolynomialMvPowerData p W m) (τ : U.S →+* U'.S) (ρ : V.S →+* V'.S) (ω : U'.S →+* V'.S) (f' : U'.S →+* A), MvPolynomialIsHomogeneousCondition U U' τ ∧ MvPolynomialIsHomogeneousCondition V V' ρ ∧
      MvPolynomialIsHomogeneousCondition U' V' ω ∧ U'.TrdegOverCondition ∧ Nontrivial V'.S ∧ ρ.comp π = ω.comp τ ∧ f'.comp τ = f ∧ ∀ r, ∃ v, (p : V'.S) ∣ ρ (y r) - ω v := by
  choose t r t1 t2 using k
  have submoduleInProof_36 : IsUnit (f (∏ i, t i)) := by rw [map_prod]; exact IsUnit.prod_univ_iff.2 t1
  obtain ⟨U₁, π₁, a1, d1, u1, x1⟩ := detLog w e1 (∏ i, t i) d (fun n => q.ne_top (Ideal.eq_top_of_isUnit_mem _ (PureShimura.FrobeniusLifts.atomBound f n) submoduleInProof_36))
    (mem_span_singleton_self _) fun _ n => (mem_span_singleton.1 n).mul_left _
  obtain ⟨f₁, rfl⟩ := x1 A f caImpl submoduleInProof_36
  obtain ⟨V₁, ρ₁, ω₁, b1Impl, b2Impl, b3Impl, x2Impl⟩ := prodIdentity_2 w toAffinePoint e3Impl a a1
  obtain ⟨F₁, rfl, c1⟩ := x2Impl B F (β.comp f₁) cbImpl e.symm
  have j : ∀ x, ω₁ (π₁ x) = ρ₁ (π x) := DFunLike.congr_fun b3Impl
  obtain ⟨T, τ, l, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := mvPolynomialEqT w ex el b2Impl (((zMod_11 p W m U₁ w).2 V₁ ω₁ b2Impl).2.2.1 d1 F₁.domain_nontrivial).1 C etaleLam
    (idealSpan_2 (ρ₁.comp y)) fun v n => ((Subring.closure_le (t := ((mk _).comp ω₁).range.comap (idealSpan_2 (ρ₁.comp y)))).2 (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨o, ho⟩ := (isUnit_of_dvd_unit (map_dvd π₁ (Finset.dvd_prod_of_mem t (Finset.mem_univ i))) u1).exists_left_inv
      have := (mapDvdIsSaturatedDvd ρ₁ (t2 i)).mul_left (ω₁ o)
      rw [map_sub, map_mul, ← j, ← j, mul_sub, ← mul_assoc, ← map_mul, ho, map_one, one_mul, ← map_mul] at this
      exact ⟨_, (finsuppEqS.2 this).symm⟩) (le n)).imp fun _ => Eq.symm
  obtain ⟨f₂, rfl, f4⟩ := existsInjectiveIdealSpan el w.1 T.pad ((e3Impl p W m U₁ w).1 T τ g1) s caImpl cbImpl (x := f₁) (F := F₁.comp l)
    (by rw [RingHom.comp_assoc, g2, c1]) fun v => (subgroupInProof_2 (((mk _).comp β).range.comap (idealSpan_2 F₁))
      (fun u => ⟨f₁ u, congrArg (mk _) (DFunLike.congr_fun c1 u).symm⟩) (fun u => by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
        exact (h u).imp fun _ n => (finsuppEqS.2 n).symm) v).imp fun _ => Eq.symm
  obtain ⟨U₂, π₂, f₃, i1Impl, i2Impl, rfl⟩ := aevalIdentity_5 w e1 caImpl q f₂
  obtain ⟨V₂, ρ₂, ω, j1Impl, j2Impl, hValuationSubringGtPowerSeries, powBoundInProof_2⟩ := prodIdentity_2 w toAffinePoint e3Impl (aevalInProof_4 g1 b2Impl g2) i1Impl
  obtain ⟨F₂, -⟩ := powBoundInProof_2 B F₁ (β.comp f₃) cbImpl f4
  have j' : ∀ x, ω (π₂ x) = ρ₂ (l x) := DFunLike.congr_fun hValuationSubringGtPowerSeries
  exact ⟨U₂, V₂, π₂.comp (τ.comp π₁), ρ₂.comp ρ₁, ω, f₃, (a1.comp g1).comp i1Impl, b1Impl.comp j1Impl, j2Impl, i2Impl, F₂.domain_nontrivial,
    RingHom.ext fun u => ((j' _).trans (congrArg ρ₂ ((DFunLike.congr_fun g2 _).trans (j u)))).symm, rfl,
    fun u => (continuousLinearMapInProof (mk _ u)).elim fun v n => ⟨π₂ v, by rw [j']; exact map_sub ρ₂ _ _ ▸ mapDvdIsSaturatedDvd ρ₂ (finsuppEqS.1 n)⟩⟩
theorem isAlgebraicRange [Algebra A B] (i : Function.Injective (algebraMap A B)) {Z : Subring A} {x : R →+* A} (h : ∀ r, x r ∈ Z) {u : A}
    (k : IsAlgebraic ((algebraMap A B).comp x).range (algebraMap A B u)) : IsAlgebraic Z u := by
  obtain ⟨θ, e⟩ := famEqConstantCoeff (algebraMap Z B) (i.comp Subtype.val_injective) ((algebraMap A B).comp x).range.subtype
    (by rintro ⟨_, r, rfl⟩; exact ⟨⟨_, h r⟩, rfl⟩)
  exact (isAlgebraic_algebraMap_iff i).1 (k.ringHom_of_comp_eq θ (RingHom.id B) (.of_comp (f := algebraMap Z B) (by
    rw [← RingHom.coe_comp, e]; exact Subtype.val_injective)) e)
theorem isAlgebraicInProof_38 [IsDomain B] {n : ℕ} {Z : Subring B} (h : ∀ a, β a ∈ Z) {g : FlipCondition n B} {k : FlipCondition n A} (d : β k.det ≠ 0)
    (a : ∀ i j, IsAlgebraic Z ((g * k.map β) i j)) (i j) : IsAlgebraic Z (g i j) := by
  have u : ∀ a, IsAlgebraic Z (β a) := fun a => isAlgebraic_algebraMap (⟨_, h a⟩ : Z)
  refine .of_mul (mem_nonZeroDivisors_of_ne_zero d) (u _) ?_
  rw [show β k.det * g i j = (g * k.map β * k.adjugate.map β) i j by
    rw [mul_assoc, show k.adjugate.map β = (k.map β).adjugate from β.map_adjugate k, mul_adjugate, mul_smul_comm, mul_one, β.map_det]
    rfl, Matrix.mul_apply]
  exact sum_mem (S := Subalgebra.algebraicClosure Z B) fun l _ => (a i l).mul (u _)
theorem valuationSubringValuation {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ} {g : FlipCondition n A} (h : ∀ i j, g i j ≠ 0 → H.wt i - H.wt j ∈ ChevalleyGroups.evalGt ⊤ μ) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g :=
  fun i j c => by_contra fun z => c.ne (sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (h i j z).2))
def IsRegularDetCondition : Prop := CharZeroLieRingCondition fun p _ _ H μ _ _ => ∀ (A : Type) [CommRing A], IsRegularIsAdicCompleteCondition p A → PadicFrobenius.FrobeniusMatrices.TwoFamGenSymData H μ A ∧ ∀ (σ : A →+* A) N, ∀ x ∈ PeriodPairMatrixPrimData p H μ σ N,
  AddSubgroupMonoEqZeroOfNegEqZeroOf H μ x ∧ ∀ (B : Type) [CommRing B] (j : A →+* B), IsRegular (p : B) → IsRegular (x.map j).det
theorem isHomogeneousMemAlgebraMap : IsRegularDetCondition := fun _ _ H s => (algebIdentity s).imp fun c g => ⟨g.1, fun _ p μ hp l w A _ pa => by
  have G := (g.2 p μ hp l w).2 A _ pa.2 (mem_span_singleton_self _)
  have γ : ChevalleyGroups.TwoFamGenSymData H A := ⟨isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.powEqDet),
    isUnit_of_mul_isUnit_left (y := 2) (by norm_num; exact G.powEqDet), G.k, fun i hi => by
      have := congrArg (Int.castRingHom A).mapMatrix (s.expIdentity i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from ChevalleyGroups.derivativeEqCoeff i] at this
      rw [ChevalleyGroups.derivativeEqCoeff]; exact this⟩
  refine ⟨G, ?_⟩
  rintro σ N _ ⟨ν, k, ⟨h, -⟩, -, rfl⟩
  refine ⟨mulEqSubmodule (diagonalInProof _) (valuationSubringValuation fun i j => not_imp_comm.1 ((γ.submoduleBound_2 h).2 i j)), fun B _ j r => ?_⟩
  rw [Matrix.map_mul, det_mul, diagonalMapMapZeroEq, sumSubDistribSubEqAddNegGt, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact (r.pow _).mul (isUnitDet ((γ.lieInProof_4 h).1.map j.mapMatrix)).isRegular⟩

end PureShimura.PadicEtaleCharts.ToIsHausdorffIsRegularTheory
