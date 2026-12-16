import P.PadicFrobeniusMethod.EtaleChartHenselLifting.SubmoduleSubmonoidEnd

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.IsOpenConvexCondition
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open PureShimura.FrobeniusLifts (PadEtaleLamValuationBoundLeData valuationBound_17 elimMono_2 flatInProof_2 spanInProof_3 atomBound spanInProof_2 flatStarIdentity Et cEqZero)
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ Λ' : ChevalleyGroups.LtImpl l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : HasDerivAtCondition n m R} {b : HasDerivAtCondition n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : FlipCondition n A}
  {Z Z' : MatrixMvPolynomialCondition n A}

theorem polynomialIdentity_2 (E : TwoFamGenSymData H μ A) (ok : a.SubringLamCondition p H μ Λ) (P : IsRegularIsAdicCompleteCondition p A) (c : B →+* A) (J : Ideal B) (lm : B →+ A)
    (h : ∀ u ∈ J, ∀ v, lm (v * u) = c v * lm u) (d : KillKillData B) {r : A} (coeffIffRange : IsRegular r) (d0 : ∀ u, c (d u) = 0)
    (d1 : ∀ u, lm (d u) = r * lm u) (submoduleExpIdentity_5 : ∀ u ∈ J, d u ∈ J) {z : R' →+* B} {y y' : R →+* B} {Γ Γ' : FlipCondition n B}
    (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ Γ) (f' : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ Γ') (t : MvPowerSeriesLiftCondition H b a d z y Γ) (t' : MvPowerSeriesLiftCondition H b a d z y' Γ') (u : IsRegular (Γ.map c).det)
    (e : c.comp y = c.comp y') (hy : ∀ f, y f - y' f ∈ J) (hg : ∀ i j, (Γ - Γ') i j ∈ J) :
    (∀ f, lm (y f - y' f) = 0) ∧ ∀ i j, lm ((Γ - Γ') i j) = 0 := by
  have m1 : ∀ M N : FlipCondition n B, (∀ i j, M i j ∈ J) → (M * N).map lm = M.map lm * N.map c ∧ (N * M).map lm = N.map c * M.map lm :=
    fun M N q => ⟨Matrix.ext fun i j => by simp [mul_apply, mul_comm (M _ _), h _ (q _ _), mul_comm (c _)],
      Matrix.ext fun i j => by simp [mul_apply, h _ (q _ _)]⟩
  have prodEqMul : ∀ {m : ℕ} (s : Fin m → B) (v : Fin m → MatrixMvPolynomialCondition n B), (ad H.L B (∑ j, d (s j) • v j)).map c = 0 := fun s v => by
    rw [← algebraMapIdentity_2, show c ∘ _ = 0 from funext fun i => by simp [d0], L.valueEqZero]
  unfold MvPowerSeriesLiftCondition at t t'
  have o := prodEqMul (fun j => z (b.t j)) fun j q => z (b.A j q)
  have o' := prodEqMul (fun j => y' (a.t j)) fun j q => y' (a.A j q)
  have w : ∀ q, (∑ j, d (y (a.t j)) • (fun q => y (a.A j q)) - ∑ j, d (y' (a.t j)) • fun q => y' (a.A j q)) q =
      ∑ j, (y (a.A j q) * d (y (a.t j) - y' (a.t j)) + d (y' (a.t j)) * (y (a.A j q) - y' (a.A j q))) := fun q => by
    simp only [Pi.sub_apply, Finset.sum_apply, ← Finset.sum_sub_distrib, map_sub, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  beta_reduce at o o'
  generalize ad H.L B (∑ j, d (z (b.t j)) • fun q => z (b.A j q)) = U at t t' o
  generalize (∑ j, d (y (a.t j)) • fun q => y (a.A j q)) = ω at t w
  generalize (∑ j, d (y' (a.t j)) • fun q => y' (a.A j q)) = ω' at t' w o'
  have w1Impl : ∀ q, (ω - ω') q ∈ J := fun q => w q ▸ sum_mem fun j _ => add_mem (J.mul_mem_left _ (submoduleExpIdentity_5 _ (hy _))) (J.mul_mem_left _ (hy _))
  obtain ⟨v, hvImpl⟩ : ∃ v : MatrixMvPolynomialCondition n A, ∀ q, v q = ∑ j, lm (y (a.t j) - y' (a.t j)) * c (y (a.A j q)) := ⟨_, fun _ => rfl⟩
  have w2Impl : (ad H.L B (ω - ω')).map lm = r • ad H.L A v := Matrix.ext fun i j => by
    rw [Matrix.map_apply, Matrix.smul_apply, sumIdentity_18, sumIdentity_18, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_comm, h _ (w1Impl q), map_intCast, w, hvImpl, map_sum, ← mul_assoc, mul_comm, Finset.mul_sum]
    refine congrArg (· * _) (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_add, h _ (submoduleExpIdentity_5 _ (hy _)), h _ (hy _), d0, d1]; ring
  have k : (Γ - Γ').map d + (Γ - Γ') * U = ad H.L B (ω - ω') * Γ + ad H.L B ω' * (Γ - Γ') := by
    rw [Matrix.map_sub _ (map_sub d), L.subIdentity, sub_mul, sub_mul, mul_sub, ← t, ← t']; abel
  have k := congrArg (·.map lm) k
  simp only [Matrix.map_add _ (map_add lm)] at k
  rw [(m1 _ _ hg).1, (m1 _ _ hg).2, (m1 _ _ fun i j => sumIdentity_18 (ω - ω') i j ▸ sum_mem fun q _ => J.mul_mem_right _ (w1Impl q)).1, o, o', w2Impl,
    mul_zero, zero_mul, add_zero, add_zero, smul_mul_assoc,
    show ((Γ - Γ').map d).map lm = r • (Γ - Γ').map lm from Matrix.ext fun _ _ => d1 _] at k
  have k := gIdentity_2 coeffIffRange k
  have s := E.mvPolynomialInProof_9 (blockTriangularIff.1 (aIdentityAddMem (kerRange f c) u fun i j q => by
    rw [← k, Matrix.map_apply, Matrix.sub_apply, f i j q, f' i j q, sub_zero, map_zero]))
  obtain ⟨ε, un⟩ := ok.flipCondition
  have un := un.map (c.comp y)
  rw [RingHom.map_det] at un
  have z0 : (fun j => lm (y (a.t j) - y' (a.t j))) = 0 := by
    rw [← vecMul_one fun j => lm _, ← mul_nonsing_inv _ un, ← vecMul_vecMul, show _ ᵥ* (c.comp y).mapMatrix (of _) = 0 from
      funext fun j =>
      (hvImpl (ε j).1).symm.trans (by_contra fun q => by
        have : 0 ≤ H.wt _ ⬝ᵥ μ := s _ q
        have := (ε j).2.1
        omega), zero_vecMul]
  have := P.2
  refine ⟨Et.rangeIdentity_7 ok.etaleLam (mem_span_singleton_self (p : A)) (x := c.comp y) (δ := lm.comp (y.toAddMonoidHom - y'.toAddMonoidHom))
    (fun f g => ?_) (congrFun z0), fun i j => ?_⟩
  · show lm (y (f * g) - y' (f * g)) = c (y f) * lm (y g - y' g) + c.comp y g * lm (y f - y' f)
    rw [e, RingHom.comp_apply, ← h _ (hy _), ← h _ (hy _), ← map_add, map_mul, map_mul]
    congr 1; ring
  · rw [show v = 0 from funext fun q => by simp [hvImpl, congrFun z0], L.valueEqZero, zero_mul] at k
    exact congrFun (congrFun k i) j

open MvPowerSeries
variable {ι : Type}
def idealMvPowerSeries_7 (s : ι →₀ ℕ) : Ideal (MvPowerSeries ι A) where
  carrier := {u | ∀ t < s, coeff t u = 0}
  add_mem' a b t h := by rw [map_add, a t h, b t h, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' c u a t h := by
    classical
    rw [smul_eq_mul, coeff_mul]
    exact Finset.sum_eq_zero fun q e => by rw [a q.2 ((le_add_self.trans (Finset.HasAntidiagonal.mem_antidiagonal.1 e).le).trans_lt h), mul_zero]
theorem coeffEqConstantCoeff_3 {s : ι →₀ ℕ} (u : MvPowerSeries ι A) (h : u ∈ idealMvPowerSeries_7 s) (v) : coeff s (v * u) = constantCoeff v * coeff s u := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (0, s) (fun q e ne => ?_) (by simp), coeff_zero_eq_constantCoeff_apply]
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at e
  rw [h q.2 (lt_of_le_of_ne (le_add_self.trans e.le) fun c => ne (Prod.ext (by simpa [c] using e) c)), mul_zero]
theorem euImpl (i : ι) : ∃ d : KillKillData (MvPowerSeries ι A), ∀ u s, coeff s (d u) = s i * coeff s u := by
  classical
  obtain ⟨D, h⟩ : ∃ D : MvPowerSeries ι A → MvPowerSeries ι A, ∀ u s, coeff s (D u) = s i * coeff s u :=
    ⟨fun u s => s i * coeff s u, fun _ _ => rfl⟩
  refine ⟨PureShimura.FrobeniusLifts.numGt (.mk' D fun u v => MvPowerSeries.ext fun s => by simp [h, mul_add]) fun u v => MvPowerSeries.ext fun s => ?_, h⟩
  show coeff s (D _) = coeff s (u * D v + v * D u)
  rw [mul_comm v, map_add, h, coeff_mul, coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q e => ?_
  rw [h, h, ← congrArg (· i) (Finset.HasAntidiagonal.mem_antidiagonal.1 e), Finsupp.add_apply, Nat.cast_add]; ring

theorem distIdentity_6 : IsAlgClosedCharZeroCondition_4 := subfieldImp fun p n _ H μ Λ _ K _ R _ a ok A _ _ ι _ _ _ _ b N x y Γ Γ' P e f e1 e2 => by
  have : ∀ s, (∀ r, coeff s (y true r - y false r) = 0) ∧ ∀ i j, coeff s ((Γ true - Γ false) i j) = 0 := fun s => by
    induction s using WellFoundedLT.induction with
    | ind s ih =>
      obtain rfl | s0 := eq_or_ne s 0
      · exact ⟨fun r => (map_sub constantCoeff _ _).trans (sub_eq_zero.2 (RingHom.congr_fun e1 r)), fun i j =>
          (map_sub constantCoeff _ _).trans (sub_eq_zero.2 (congrFun (congrFun e2 i) j))⟩
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 s0
      obtain ⟨d, hd⟩ := euImpl (A := A) i
      have := P.2
      obtain ⟨w, hw⟩ := PureShimura.FrobeniusLifts.factorizationIdentity K.hp (mem_span_singleton_self (p : A)) hi
      have modularFormDiscriminant_2 : ∀ c, d (C c) = 0 := fun c => MvPowerSeries.ext fun t => by
        classical
        rw [hd, coeff_C]; split_ifs with q <;> simp [q]
      exact polynomialIdentity_2 (K.valuationLtOne P) ok P constantCoeff (idealMvPowerSeries_7 s) (coeff s).toAddMonoidHom coeffEqConstantCoeff_3 d (hw ▸ (P.1.pow _).mul w.isRegular)
        (fun u => (hd u 0).trans (by simp)) (hd · s) (fun u q t l => by rw [hd, q t l, mul_zero]) (f _).1 (f _).1 ((f _).2 d modularFormDiscriminant_2)
        ((f _).2 d modularFormDiscriminant_2) (isRegularDet_2 (g' := Γ'.map constantCoeff) (P.1.pow N) (by
          rw [← Matrix.map_mul, e]; ext i j; simp [one_apply, apply_ite constantCoeff])) e1 (fun r t l => (ih t l).1 r)
        fun i j t l => (ih t l).2 i j
  exact ⟨RingHom.ext fun r => sub_eq_zero.1 (MvPowerSeries.ext fun s => (this s).1 r),
    sub_eq_zero.1 (Matrix.ext fun i j => MvPowerSeries.ext fun s => (this s).2 i j)⟩

end PureShimura.PadicEtaleCharts.IsOpenConvexCondition
