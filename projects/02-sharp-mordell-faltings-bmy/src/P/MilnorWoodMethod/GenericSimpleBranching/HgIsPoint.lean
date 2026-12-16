import P.MilnorWoodMethod.GenericSimpleBranching.CentralTransport
import P.MilnorWoodMethod.GenericSimpleBranching.HgIsPoint2

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
open GenusImpl (MvPolynomialPolynomialConstBallData CoeffCondition_2)
open PointedCurveAlgebra (existsMvPolynomialAeval_2 OrderEncardCondition CoeffConditionCondition pts shift monicInProof_2 natDegreeEqD)

private lemma smulDefHahnSeriesEq {R : Type} [CommRing R] (S : Subalgebra R R⸨X⸩) (r : R) (y : S) :
    ((r • y : S) : R⸨X⸩) = r • (y : R⸨X⸩) := by
  ext n
  simp [Algebra.smul_def, HahnSeries.algebraMap_apply']

private lemma valueEqSum_2 (pl : MetricDistPData) {R : Type} [CommRing R] {g m : ℕ} {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl)
    {p : ℕ → R} (hp : IsPointInProof C p) (a : Fin m → R) : valueImpl p (shift C m a) = p m + ∑ j, a j * p j := by
  obtain ⟨⟨χ, hχ⟩, hf, -⟩ := (pl R g C hC).2 p hp
  have hmem : ∀ j, C.f j ∈ C.ring := fun j => Algebra.subset_adjoin ⟨j, rfl⟩
  have hs : shift C m a = ((⟨C.f m, hmem m⟩ + ∑ j, a j • ⟨C.f j, hmem j⟩ : C.ring) : R⸨X⸩) := by
    simp only [shift, Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, smulDefHahnSeriesEq]
  rw [hs, ← hχ, map_add, map_sum]
  simp only [map_smul]
  simp only [hχ, hf, smul_eq_mul]

private lemma injectiveIffUniv {n : ℕ} (x : Fin n → ℂ) : Function.Injective x ↔
    ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (x q.1 - x q.2) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_ne_zero, Prod.forall]
  exact ⟨fun h a b hab => h.ne hab, fun h a b hab => by_contra fun hNeInProof => h a b hNeInProof hab⟩

private lemma injectiveGtValue (e : DegreeMvPolynomialCondition) (sp : EvenLatticeCondition) {g n k : ℕ} {M : CellData ℂ g n} (hM : M.IsAdmissibleImpl)
    (hinj : Function.Injective M.val) (hg : 2 * g + 2 ≤ k) : ∃ a' : Fin (k + 1) → ℤ,
      Function.Injective fun i => valueImpl (M.val i) (shift M.toMvPolynomialPolynomialConstBallData (k + 1) fun j => (a' j : ℂ)) := by
  let L : Fin n → Fin n → MvPolynomial (Fin (k + 1)) ℂ := fun i j =>
    MvPolynomial.C (M.val i (k + 1) - M.val j (k + 1)) +
      ∑ l : Fin (k + 1), MvPolynomial.C (M.val i l - M.val j l) * MvPolynomial.X l
  have hL : ∀ x i j, MvPolynomial.eval x (L i j) =
      (M.val i (k + 1) - M.val j (k + 1)) + ∑ l : Fin (k + 1), (M.val i l - M.val j l) * x l := by
    intro x i j
    simp [L]
  have hvalImpl : ∀ (x : Fin (k + 1) → ℂ) i,
      valueImpl (M.val i) (shift M.toMvPolynomialPolynomialConstBallData (k + 1) x) = M.val i (k + 1) + ∑ l, x l * M.val i l :=
    fun x i => valueEqSum_2 e.points hM.1 (hM.2 i) x
  have hNeInProof : ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), L q.1 q.2 ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    rintro ⟨i, j⟩ hq hzeroImpl
    have hij : i ≠ j := (Finset.mem_filter.1 hq).2
    have h0 : M.val i (k + 1) - M.val j (k + 1) = 0 := by
      have := hL 0 i j
      simp only [hzeroImpl, map_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
      exact this.symm
    have hl : ∀ l : Fin (k + 1), M.val i l = M.val j l := by
      intro l
      have := hL (Pi.single l 1) i j
      simp only [hzeroImpl, map_zero, h0, zero_add, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      exact (sub_eq_zero.1 this.symm)
    have hp := (e.points ℂ g M.toMvPolynomialPolynomialConstBallData hM.1).2
    obtain ⟨χ, hχ⟩ := (hp _ (hM.2 i)).1
    obtain ⟨χ', hχ'⟩ := (hp _ (hM.2 j)).1
    have hf := (hp _ (hM.2 i)).2.1
    have hf' := (hp _ (hM.2 j)).2.1
    have hShift_2 : χ = χ' := (sp g k M.toMvPolynomialPolynomialConstBallData hM.1 hg).1 χ χ' fun l y hy => by
      rw [hχ, hχ', hy, hf, hf']
      exact hl ⟨l, by omega⟩
    refine hij (hinj (funext fun l => ?_))
    have hmem : M.f l ∈ M.ring := Algebra.subset_adjoin ⟨l, rfl⟩
    rw [← hf, ← hf']
    exact (hχ ⟨_, hmem⟩).symm.trans ((congrArg (fun χ₀ => χ₀ ⟨_, hmem⟩) hShift_2).trans (hχ' ⟨_, hmem⟩))
  obtain ⟨a', ha'⟩ := PointedCurveAlgebra.mvPolynomialNeZero_22 hNeInProof
  refine ⟨a', (injectiveIffUniv _).2 ?_⟩
  rw [MvPolynomial.eval_prod] at ha'
  convert ha' using 2 with q
  rw [hL, hvalImpl, hvalImpl, add_sub_add_comm, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)

theorem hgIsPoint : ArithmeticCondition_142 := by
  intro e finiteTypeEqSpec differentiableOnGtEval sp valuationLtOne g n k d R _ _ _ _ M hM hS hinj hg hd
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hptImpl : ∀ i (ρ : R →+* ℂ), IsPointInProof (M.toMvPolynomialPolynomialConstBallData.map ρ) (ρ ∘ M.val i) ∧
      ∀ y, valueImpl (ρ ∘ M.val i) (y.map ρ) = ρ (valueImpl (M.val i) y) :=
    fun i ρ => ((e.points R g M.toMvPolynomialPolynomialConstBallData hM.1).2 _ (hM.2 i)).2.2.2.2.1 ℂ ρ
  have hV : ∀ ρ : R →+* ℂ, (M.map ρ).IsAdmissibleImpl :=
    fun ρ => ⟨((e.leadingInProof g R M.toMvPolynomialPolynomialConstBallData hM.1).2.2.2.2 ℂ ρ).1, fun i => (hptImpl i ρ).1⟩
  have hsh : ∀ (ρ : R →+* ℂ) (m : ℕ) (b : Fin m → ℤ),
      shift (M.map ρ).toMvPolynomialPolynomialConstBallData m (fun j => (b j : ℂ)) = (shift M.toMvPolynomialPolynomialConstBallData m fun j => (b j : R)).map ρ := by
    intro ρ m b
    show shift (M.toMvPolynomialPolynomialConstBallData.map ρ) m _ = _
    rw [← PointedCurveAlgebra.shiftIdentity]
    simp only [map_intCast]
  have arithmeticCondition_167 : ∀ (ρ : R →+* ℂ) (m : ℕ) (b : Fin m → ℤ) i,
      valueImpl ((M.map ρ).val i) (shift (M.map ρ).toMvPolynomialPolynomialConstBallData m (fun j => (b j : ℂ))) =
        ρ (valueImpl (M.val i) (shift M.toMvPolynomialPolynomialConstBallData m fun j => (b j : R))) := by
    intro ρ m b i
    rw [hsh]
    exact (hptImpl i ρ).2 _
  obtain ⟨ι, hι⟩ := PointedCurveAlgebra.existsInjective_2 R
  have hInjectiveEqAlgebraMap_4 : Function.Injective (M.map ι).val := fun i j h => hinj (funext fun l => hι (congrFun h l))
  obtain ⟨a', ha'⟩ := injectiveGtValue (k := k) e sp (hV ι) hInjectiveEqAlgebraMap_4 (by omega)
  obtain ⟨Q, hAevalGtElim, hQ⟩ := valuationLtOne g n k d (M.map ι) (fun j => (a' j : ℂ)) (hV ι) hg hd
  obtain ⟨a, ha⟩ := PointedCurveAlgebra.mvPolynomialNeZero_22 hAevalGtElim
  have hBaseChangeIdentity_3 : ∀ ρ : R →+* ℂ, ∃ w : TopologicalSpaceCarrier k d n,
      ShiftValueCondition (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) w ∧
      (∀ v, ShiftValueCondition (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) v → v = w) ∧
      ∀ i, (w.1.F (w.2 i).1).IsRoot (w.2 i).2 := by
    intro ρ
    obtain ⟨w, hShift_9, hSmulLe, hw₁, hw₂, hw₃, hw⟩ := differentiableOnGtEval g n k d Unit ⊤ (M.map ρ).cardLeDistBound (fun _ => M.map ρ) (fun _ j => (a j : ℂ))
      (fun _ j => (a' j : ℂ)) hk hg' hd (fun _ => ⟨hV ρ, rfl⟩) (fun _ => Algebra.mem_top)
      (fun _ => Algebra.mem_top) (fun _ => Algebra.mem_top)
    exact ⟨w (), ((hw ()).1 _).2 rfl, fun v hvImpl => ((hw ()).1 v).1 hvImpl, fun i => ((hw ()).2.2 i).1⟩
  obtain ⟨c, hc, H⟩ := e.arithmeticCondition_16 g k d hk hd
  obtain ⟨φ, hφ, measurableInProof_43⟩ := e.leadingInProof.logBound_8 hM.1 hg' fun j => (a j : R)
  obtain ⟨f, hf, hfm⟩ := e.leadingInProof.logBound_8 hM.1 (hg'.trans k.le_succ) fun j => (a' j : R)
  obtain ⟨eCImpl, D, hD⟩ := H R M.toMvPolynomialPolynomialConstBallData φ.1 f.1 hM.1 φ.2 f.2 measurableInProof_43 hfm
  obtain ⟨hsep, hSeparableIdentity_8⟩ := PointedCurveAlgebra.separableIdentity D d
  obtain ⟨Θ, hΘ⟩ := finiteTypeEqSpec k hk
  obtain ⟨T, hT⟩ : ∃ T : Fin n → R, T = fun i => valueImpl (M.val i) (shift M.toMvPolynomialPolynomialConstBallData k fun j => (a j : R)) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin n → R, Y = fun i => valueImpl (M.val i) (shift M.toMvPolynomialPolynomialConstBallData (k + 1) fun j => (a' j : R)) :=
    ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : R, h = hsep * (∏ i, MvPolynomial.aeval (fun o : Option (CardZModCondition k) => o.elim (T i) eCImpl) Θ) *
      (∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (T q.1 - T q.2)) *
      ∏ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2), (Y q.1 - Y q.2) := ⟨_, rfl⟩
  have key : ∀ (ρ : R →+* ℂ) (u : TopologicalSpaceCarrier k d n), ShiftValueCondition (M.map ρ) (fun j => (a j : ℂ)) (fun j => (a' j : ℂ)) u →
      (ρ h ≠ 0 ↔ (orderEqLeadingCoeff u.1.2).Separable ∧ (∀ i, (u.1.F (u.2 i).1).Separable) ∧
        Function.Injective (fun i => (u.2 i).1) ∧ Function.Injective (fun i => (u.2 i).2)) := by
    intro ρ u hu
    have hfst : (fun i => (u.2 i).1) = fun i => ρ (T i) := funext fun i => by
      rw [hu.2 i, hT]
      exact arithmeticCondition_167 ρ k a i
    have hsnd : (fun i => (u.2 i).2) = fun i => ρ (Y i) := funext fun i => by
      rw [hu.2 i, hY]
      exact arithmeticCondition_167 ρ (k + 1) a' i
    obtain ⟨φ', hφ', hLeadingLogBound⟩ := e.leadingInProof.logBound_8 (hV ρ).1 hg' fun j => (a j : ℂ)
    obtain ⟨f', hf', hToSubringEqPolynomial⟩ := e.leadingInProof.logBound_8 (hV ρ).1 (hg'.trans k.le_succ) fun j => (a' j : ℂ)
    have hplImpl := hu.1 φ' f' hφ' hf'
    obtain ⟨v, hvImpl, hMatrixMembership, rationalInProof_3⟩ := hD ρ φ' f' (by rw [hφ', hsh, hφ]) (by rw [hf', hsh, hf])
    have hA := e.arithmeticCondition_3.1 g _ (hV ρ).1
    have h1 : u.1.1 = ρ ∘ eCImpl :=
      ((e.leadingInProof_2 _ g k φ' f' hA hk hLeadingLogBound hToSubringEqPolynomial).2.1.unique hplImpl.2.2.1 hvImpl.2.2.1).trans hMatrixMembership
    have h2 : orderEqLeadingCoeff u.1.2 = orderEqLeadingCoeff v.2 := (e.arithmeticCondition_6 _ g k φ' f' hA hk hLeadingLogBound hToSubringEqPolynomial).1.unique
      ⟨monicInProof_2 _, hplImpl.2.2.2⟩ ⟨monicInProof_2 _, hvImpl.2.2.2⟩
    have hs : (orderEqLeadingCoeff u.1.2).Separable ↔ ρ hsep ≠ 0 := by
      rw [h2]
      exact hSeparableIdentity_8 ρ c _ (Int.cast_ne_zero.2 hc) (monicInProof_2 _) (natDegreeEqD _) rationalInProof_3
    have hθ : (∀ i, (u.1.F (u.2 i).1).Separable) ↔
        ∏ i, ρ (MvPolynomial.aeval (fun o : Option (CardZModCondition k) => o.elim (T i) eCImpl) Θ) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      refine forall_congr' fun i => ?_
      have hMvPolynomialIdentity_46 : ρ (MvPolynomial.aeval (fun o : Option (CardZModCondition k) => o.elim (T i) eCImpl) Θ) =
          MvPolynomial.aeval (fun o : Option (CardZModCondition k) => o.elim (ρ (T i)) (ρ ∘ eCImpl)) Θ := by
        refine (MvPolynomial.comp_aeval_apply _ ρ.toIntAlgHom Θ).trans (congrArg (MvPolynomial.aeval · Θ) ?_)
        funext o
        cases o <;> rfl
      rw [← hΘ d u.1 (u.2 i).1, congrFun hfst i, h1, hMvPolynomialIdentity_46]
      simp
    rw [hfst, hsnd, injectiveIffUniv, injectiveIffUniv, hs, hθ, hh]
    simp only [map_mul, map_prod, map_sub, mul_ne_zero_iff, and_assoc]
  have hAlgebraMapNeRoot : ι h ≠ 0 := by
    obtain ⟨w, hw, -, -⟩ := hBaseChangeIdentity_3 ι
    have hgood := (hQ (fun j => (a j : ℂ)) w ha hw).2.2 ⟨hS ℂ ι hι, hInjectiveEqAlgebraMap_4⟩
    have hY' : (fun i => (w.2 i).2) = fun i =>
        valueImpl ((M.map ι).val i) (shift (M.map ι).toMvPolynomialPolynomialConstBallData (k + 1) fun j => (a' j : ℂ)) :=
      funext fun i => by rw [hw.2 i]
    exact (key ι w hw).2 ⟨hgood.1.2, fun i => (hgood.2.1 i).2.1, hgood.2.2, hY' ▸ ha'⟩
  refine ⟨a, a', h, fun h0 => hAlgebraMapNeRoot (by rw [h0, map_zero]), fun ρ u hρ hu => ?_⟩
  obtain ⟨hs, hF, h1, h2⟩ := (key ρ u hu).1 hρ
  obtain ⟨w, -, hwu, oneLeExpExp⟩ := hBaseChangeIdentity_3 ρ
  obtain rfl := hwu u hu
  obtain ⟨φ', hφ', hLeadingLogBound⟩ := e.leadingInProof.logBound_8 (hV ρ).1 hg' fun j => (a j : ℂ)
  obtain ⟨f', hf', -⟩ := e.leadingInProof.logBound_8 (hV ρ).1 (hg'.trans k.le_succ) fun j => (a' j : ℂ)
  have hplImpl := hu.1 φ' f' hφ' hf'
  have hA := e.arithmeticCondition_3.1 g _ (hV ρ).1
  exact ⟨⟨(e.arithmeticCondition_9 _ g k d φ' f' u.1 hA hk hplImpl).2.1 hs, fun i => ⟨mem_univ _, hF i, oneLeExpExp i⟩, h1⟩, h2⟩

end Arithmetic.MilnorWood.MarkedCurves.PointsLaurentSeriesTheory
