module
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.ValueIdentity
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.AevalIdentity2
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.GeneratesEqUniv
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.HomogeneousEqPointSubmodule
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.HgenMvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_10
open MvPolynomial LogForms

variable (S : UltrafilterTendstoTendstoCharZero) {K : Type} [Field K] [Algebra S.k K] {o : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K}

theorem valueIdentity_19 (hgen : S.ω.IntermediateFieldAdjoinCondition_4 o ζ) (Φ : S.ω.DerivDerivationVolumeMinorData o ζ)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (hValueNeZero_28 : ζ b ≠ 0)
    (d : Fin S.ω.g → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k)
    (hd : ∀ i l, ∑ a, algebraMap S.k K (Φ.e i a) * aeval (fun m => ζ m / ζ b) (d a l) = Φ.D i (ζ l / ζ b))
    {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀] {Z : S.G.Point K₀}
    (hZImpl : S.supportMatrix Z = Set.univ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (x : Fin (S.r + 1) → L) (hx : S.ω.AevalCondition b x) (D : Derivation S.E L L) (l : Fin (S.r + 1)) :
    D (x l) = ∑ a, S.ω.value a b x D * aeval x (d a l) := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let N := Finset.univ.sup fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree
  choose detIsHomogeneous hDenLeH using fun a m => aevalIdentity_35 (d a m) b N
    (Finset.le_sup (f := fun p : Fin S.ω.g × Fin (S.r + 1) => (d p.1 p.2).totalDegree) (Finset.mem_univ (a, m)))
  obtain ⟨mvPolynomialGt_4, hxP⟩ : ∃ P : S.G.Point L, P.SrcCompatAevalIffTgtData x :=
    Point.existsPoint S.homogeneous hx.2.2 ⟨b, hx.1, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨o₁, e, he, hMulNeMulNeZero_4⟩ : ∃ o₁ e, S.ω.AevalCondition o₁ e ∧ (0 : S.G.Point S.E).SrcCompatAevalIffTgtData e :=
    Point.existsPointSmul S.homogeneous _
  have hZ0 : Z.Specialises S.E (0 : S.G.Point S.E) := by
    have : (0 : S.G.Point S.E) ∈ S.supportMatrix Z := by rw [hZImpl]; trivial
    exact this
  have hOIdentity_2 : Z.1.rep o₁ ≠ 0 := hZ0.lamNeZero (Point.repInProof Z) hMulNeMulNeZero_4 (by rw [he.2.1]; exact one_ne_zero)
  obtain ⟨w, starInProof_8⟩ : ∃ w, w = (Z.1.rep o₁)⁻¹ • Z.1.rep := ⟨_, rfl⟩
  have hPointIdentity : Z.SrcCompatAevalIffTgtData w := starInProof_8 ▸ (Point.repInProof Z).smul (inv_ne_zero hOIdentity_2)
  have hwo : w o₁ = 1 := by simp [starInProof_8, hOIdentity_2]
  have hwc : S.ω.AevalCondition o₁ w := ⟨he.1, hwo, fun i => hPointIdentity.aevalIffEval S.homogeneous i⟩
  have hwe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w q = 0 → aeval e q = 0 :=
    (Point.aevalEqZero_5 hPointIdentity hMulNeMulNeZero_4 hwo he.2.1).1 hZ0
  obtain ⟨M, _, _, _, _, i₀, i₁, hi⟩ := CharZeroMvPolynomialCondition.existsInjectiveTensorProduct S.k S.E K₀ L
  have hswap : Function.Injective (Algebra.TensorProduct.productMap i₁ i₀) := by
    have e' : Algebra.TensorProduct.productMap i₁ i₀ =
        (Algebra.TensorProduct.productMap i₀ i₁).comp (Algebra.TensorProduct.comm S.E L K₀).toAlgHom :=
      Algebra.TensorProduct.ext' fun a c => by simp [mul_comm]
    rw [e']
    exact hi.comp (Algebra.TensorProduct.comm S.E L K₀).injective
  obtain ⟨DifferentiableAtMatrixCondition, hValueNonneg_123, hHomogeneous_28⟩ := PointGeneratesCondition.algebraicClosureEqIdeal i₀ i₁ hi 0 D
  have hX : (S.G.map S.homogeneous (i₁.restrictScalars S.k) mvPolynomialGt_4).SrcCompatAevalIffTgtData fun m => i₁ (x m) :=
    S.G.pointGtHIdentityGt S.homogeneous _ hxP
  have hW : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).SrcCompatAevalIffTgtData fun m => i₀ (w m) :=
    S.G.pointGtHIdentityGt S.homogeneous _ hPointIdentity
  generalize hAlgebraMapEqEval : S.G.map S.homogeneous (i₁.restrictScalars S.k) mvPolynomialGt_4 = ExpCastNonnegCondition at hX
  generalize hWdef : S.G.map S.homogeneous (i₀.restrictScalars S.k) Z = submoduleInProof_105 at hW
  have hYLePow : S.supportMatrix (ExpCastNonnegCondition - submoduleInProof_105) = Set.univ := by
    obtain ⟨ex, hex⟩ := GConditionCondition.existsPointSpecialises S mvPolynomialGt_4
    refine Set.eq_univ_of_forall fun p => ?_
    have h1 : Z.Specialises S.E (ex - p) := by
      have : ex - p ∈ S.supportMatrix Z := by rw [hZImpl]; trivial
      exact this
    have := LogForms.GroupLaw.restrictScalarsSpecialises S.G S.homogeneous i₁ i₀ hswap hex h1
    rw [hAlgebraMapEqEval, hWdef, sub_sub_cancel] at this
    exact this
  let algebraicClosureInProof_20 := AlgebraicClosure K
  let hMap_297 : S.E →ₐ[S.k] algebraicClosureInProof_20 := IsAlgClosed.lift
  letI : Algebra S.E algebraicClosureInProof_20 := hMap_297.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E algebraicClosureInProof_20 := IsScalarTower.of_algebraMap_eq fun c => (hMap_297.commutes c).symm
  have hMvPolynomial_14 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k,
      aeval (fun m => algebraMap K algebraicClosureInProof_20 (ζ m)) q = algebraMap K algebraicClosureInProof_20 (aeval ζ q) := fun q =>
    CharZeroMvPolynomialCondition.aevalIdentity_21 (IsScalarTower.toAlgHom S.k K algebraicClosureInProof_20) ζ q
  have hAevalConditionIdentity_3 : S.ω.AevalCondition o fun m => algebraMap K algebraicClosureInProof_20 (ζ m) :=
    ⟨hgen.1.1, show algebraMap K algebraicClosureInProof_20 (ζ o) = 1 by rw [hgen.1.2.1, map_one], fun i => by rw [hMvPolynomial_14, hgen.1.2.2 i, map_zero]⟩
  obtain ⟨Z₁, dependsOnInProof_15⟩ : ∃ P : S.G.Point algebraicClosureInProof_20, P.SrcCompatAevalIffTgtData fun m => algebraMap K algebraicClosureInProof_20 (ζ m) :=
    Point.existsPoint S.homogeneous hAevalConditionIdentity_3.2.2 ⟨o, hAevalConditionIdentity_3.1, by simp [hgen.1.2.1]⟩
  have hSpecialisesIdentity_2 : (ExpCastNonnegCondition - submoduleInProof_105).Specialises S.E Z₁ := GConditionCondition.specialisesInProof_3 S hYLePow algebraicClosureInProof_20 Z₁
  have hYSubsetMulAction : (ExpCastNonnegCondition - submoduleInProof_105).1.rep o ≠ 0 :=
    hSpecialisesIdentity_2.lamNeZero (Point.repInProof _) dependsOnInProof_15 (by simp [hgen.1.2.1])
  obtain ⟨y, hydef⟩ : ∃ y, y = ((ExpCastNonnegCondition - submoduleInProof_105).1.rep o)⁻¹ • (ExpCastNonnegCondition - submoduleInProof_105).1.rep := ⟨_, rfl⟩
  have hSubEqHydef : (ExpCastNonnegCondition - submoduleInProof_105).SrcCompatAevalIffTgtData y := hydef ▸ (Point.repInProof _).smul (inv_ne_zero hYSubsetMulAction)
  have hyo : y o = 1 := by simp [hydef, hYSubsetMulAction]
  have h2 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval y q = 0 → aeval ζ q = 0 := by
    intro q hq
    have h := (Point.aevalEqZero_5 hSubEqHydef dependsOnInProof_15 hyo hAevalConditionIdentity_3.2.1).1 hSpecialisesIdentity_2 (MvPolynomial.map (algebraMap S.k S.E) q)
      (by rw [aeval_map_algebraMap]; exact hq)
    rw [aeval_map_algebraMap, hMvPolynomial_14] at h
    exact (map_eq_zero_iff _ (algebraMap K algebraicClosureInProof_20).injective).1 h
  have h1 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval ζ q = 0 → aeval y q = 0 := by
    intro q hq
    obtain ⟨q', hq', logHeightLeFinrank⟩ := aevalIdentity_35 q o _ le_rfl
    have h0 : aeval ζ q' = 0 := by rw [logHeightLeFinrank K ζ hgen.1.2.1, hq]
    have h3 := hgen.2.2 M (ExpCastNonnegCondition - submoduleInProof_105) q' _ hq' h0
    rw [← logHeightLeFinrank M y hyo, hydef, CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq', h3, mul_zero]
  obtain ⟨κ, hκ⟩ := existsAevalXIdentityAeval ζ hgen.2.1 y h1 h2
  have hyb : y b ≠ 0 := by
    rw [← hκ b]
    exact (map_ne_zero κ).2 hValueNeZero_28
  have hyc : ∀ m, y m / y b = κ (ζ m / ζ b) := fun m => by rw [map_div₀, hκ, hκ]
  have hLocGt : (ExpCastNonnegCondition - submoduleInProof_105).SrcCompatAevalIffTgtData fun m => κ (ζ m / ζ b) := by
    have : (fun m => κ (ζ m / ζ b)) = (y b)⁻¹ • y := funext fun m => by
      rw [← hyc]
      simp [div_eq_inv_mul]
    rw [this]
    exact hSubEqHydef.smul (inv_ne_zero hyb)
  have hAevalConditionIdentity_6 : S.ω.AevalCondition b fun m => κ (ζ m / ζ b) :=
    ⟨hb, show κ (ζ b / ζ b) = 1 by rw [div_self hValueNeZero_28, map_one], fun i => hLocGt.aevalIffEval S.homogeneous i⟩
  have hvalImpl : ∀ a, S.ω.value a b (fun m => κ (ζ m / ζ b)) (DifferentiableAtMatrixCondition.restrictScalars S.k) =
      i₁ (S.ω.value a b x D) := by
    intro a
    have e1 := S.G.evalIdentity_11 S.homogeneous a (DifferentiableAtMatrixCondition.restrictScalars S.k) hLocGt hAevalConditionIdentity_6
    have e2 := S.G.algebraMapIdentity_11 S.homogeneous (i₁.restrictScalars S.k) a (D.restrictScalars S.k)
      (DifferentiableAtMatrixCondition.restrictScalars S.k) (fun t => hHomogeneous_28 t) mvPolynomialGt_4
    have e3Impl := S.G.algebraMapIdentity_11 S.homogeneous (i₀.restrictScalars S.k) a 0 (DifferentiableAtMatrixCondition.restrictScalars S.k)
      (fun t => by simpa using hValueNonneg_123 t) Z
    have e4 : S.G.natDegreeIdentity S.homogeneous a (0 : Derivation S.k K₀ K₀) Z = 0 := by
      rw [S.G.evalIdentity_11 S.homogeneous a _ hPointIdentity hwc]
      simp [LogForms.value]
    rw [hAlgebraMapEqEval] at e2
    rw [hWdef, e4, map_zero] at e3Impl
    rw [← e1, map_sub, e2, e3Impl, sub_zero, S.G.evalIdentity_11 S.homogeneous a _ hxP hx]
    rfl
  have hRepIdentity_2 : (0 : S.G.Point L).SrcCompatAevalIffTgtData fun m => algebraMap S.E L (e m) := by
    have := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) hMulNeMulNeZero_4
    rw [map_zero] at this
    exact this
  obtain ⟨j, l₀, hjl⟩ := S.G.complete L mvPolynomialGt_4 (0 : S.G.Point L) x _ hxP hRepIdentity_2
  have hu : mvPolynomialGt_4.SrcCompatAevalIffTgtData fun m => aeval (Sum.elim x fun m => algebraMap S.E L (e m)) (S.G.law j m) := by
    have h := S.G.sound L mvPolynomialGt_4 (0 : S.G.Point L) x _ hxP hRepIdentity_2 j l₀ hjl
    have h' : (mvPolynomialGt_4 - 0).SrcCompatAevalIffTgtData _ := h
    rw [sub_zero] at h'
    exact h'
  obtain ⟨c, hc, tendstoAtTop_26⟩ := hxP.existsAlgebraMapRange hu
  let Λ : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m)
  let J : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) L := fun m =>
    ∑ t, C (D (x t)) * aeval (Sum.elim (fun t => C (x t)) X) (pderiv (Sum.inl t) (S.G.law j m))
  let v : Fin S.ω.g → L := fun a => S.ω.value a b x D
  let Q : MvPolynomial (Fin (S.r + 1)) L :=
    (J l * Λ b - Λ l * J b) * Λ b ^ N - Λ b ^ 2 * ∑ a, C (v a) * aeval Λ (detIsHomogeneous a l)
  have hfunImpl : ∀ (A : Type) [CommRing A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (fun s => φ (Sum.elim (fun t => C (x t)) X s)) = Sum.elim (fun t => φ (C (x t))) fun s => φ (X s) :=
    fun A _ φ => funext fun s => by cases s <;> rfl
  have hΛ : ∀ (A : Type) [CommRing A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ m,
        φ (Λ m) = aeval (Sum.elim (fun t => φ (C (x t))) fun s => φ (X s)) (S.G.law j m) := by
    intro A _ _ φ hφ m
    rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl, aevalEqEval_3 φ hφ, hfunImpl]
  have key : ∀ (A : Type) [Field A] [Algebra S.k A] (φ : MvPolynomial (Fin (S.r + 1)) L →+* A),
      (∀ c : S.k, φ (C (algebraMap S.k L c)) = algebraMap S.k A c) → ∀ Δ : Derivation S.k A A,
      (∀ t, Δ (φ (C t)) = φ (C (D t))) → (∀ s, Δ (φ (X s)) = 0) → φ (Λ b) ≠ 0 →
      φ Q = φ (Λ b) ^ (N + 2) * (Δ (φ (Λ l) / φ (Λ b)) -
        ∑ a, φ (C (v a)) * aeval (fun m => φ (Λ m) / φ (Λ b)) (d a l)) := by
    intro A _ _ φ hφ Δ genInProof_24 genInProof_26 hb0Impl
    have hJImpl : ∀ m, φ (J m) = Δ (φ (Λ m)) := by
      intro m
      rw [show Λ m = aeval (Sum.elim (fun t => C (x t)) X) (S.G.law j m) from rfl,
        aevalIdentity_344 φ hφ Δ D genInProof_24 genInProof_26 x]
      simp only [J, map_sum, map_mul]
    have hq := aevalIdentity_416 Δ (fun m => φ (Λ m)) hb0Impl N (fun a => d a l) (fun a => detIsHomogeneous a l)
      (fun a => hDenLeH a l) (fun a => φ (C (v a))) l
    beta_reduce at hq
    rw [← hq]
    simp only [Q, map_sub, map_mul, map_pow, map_sum, hJImpl, aevalEqEval_3 φ hφ]
  let mvPolynomialEval_47 : MvPolynomial (Fin (S.r + 1)) L →+* M := eval₂Hom (i₁ : L →+* M) fun s => i₀ (w s)
  let mvPolynomialEval_46 : MvPolynomial (Fin (S.r + 1)) L →+* L := eval₂Hom (RingHom.id L) fun s => algebraMap S.E L (e s)
  have hAlgebraMapIdentity_137 : ∀ c : S.k, mvPolynomialEval_47 (C (algebraMap S.k L c)) = algebraMap S.k M c := fun c => by
    simp [mvPolynomialEval_47, IsScalarTower.algebraMap_apply S.k S.E L, IsScalarTower.algebraMap_apply S.k S.E M]
  have algebraMapCoordBlowupChartRing : ∀ c : S.k, mvPolynomialEval_46 (C (algebraMap S.k L c)) = algebraMap S.k L c := fun c => by simp [mvPolynomialEval_46]
  have hSLImpl : ∀ P : MvPolynomial (Fin (S.r + 1)) L, mvPolynomialEval_47 P = 0 → mvPolynomialEval_46 P = 0 := fun P hP =>
    evalEqZero_62 i₁ i₀ hi w e hwe P hP
  have hArithmeticFunctionIdentity : ∀ m, mvPolynomialEval_46 (Λ m) = c * x m := by
    intro m
    rw [hΛ L mvPolynomialEval_46 algebraMapCoordBlowupChartRing]
    have := congrFun tendstoAtTop_26 m
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    have hOneIdentity_13 : (Sum.elim (fun t => mvPolynomialEval_46 (C (x t))) fun s => mvPolynomialEval_46 (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [mvPolynomialEval_46]
    rw [hOneIdentity_13]
  have hAevalIdentity_61 : ∀ m, mvPolynomialEval_47 (Λ m) = aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := by
    intro m
    rw [hΛ M mvPolynomialEval_47 hAlgebraMapIdentity_137]
    have hOneIdentity_13 : (Sum.elim (fun t => mvPolynomialEval_47 (C (x t))) fun s => mvPolynomialEval_47 (X s)) =
        Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s) := by
      funext s
      cases s <;> simp [mvPolynomialEval_47]
    rw [hOneIdentity_13]
  have hcb : mvPolynomialEval_46 (Λ b) = c := by rw [hArithmeticFunctionIdentity, hx.2.1, mul_one]
  have hMb : mvPolynomialEval_47 (Λ b) ≠ 0 := fun h0 => hc (hcb ▸ hSLImpl _ h0)
  have hHomogeneous_6 : mvPolynomialEval_47 (Λ l₀) ≠ 0 := by
    intro h0
    apply hjl
    have := hSLImpl _ h0
    rw [hΛ L mvPolynomialEval_46 algebraMapCoordBlowupChartRing] at this
    rw [← this]
    have hOneIdentity_13 : (Sum.elim (fun t => mvPolynomialEval_46 (C (x t))) fun s => mvPolynomialEval_46 (X s)) =
        Sum.elim x fun m => algebraMap S.E L (e m) := by
      funext s
      cases s <;> simp [mvPolynomialEval_46]
    rw [hOneIdentity_13]
  have hPosIdentity_2 : (ExpCastNonnegCondition - submoduleInProof_105).SrcCompatAevalIffTgtData fun m => mvPolynomialEval_47 (Λ m) := by
    have h := S.G.sound M ExpCastNonnegCondition submoduleInProof_105 _ _ hX hW j l₀ (by rw [← hAevalIdentity_61]; exact hHomogeneous_6)
    have e' : (fun m => mvPolynomialEval_47 (Λ m)) =
        fun m => aeval (Sum.elim (fun t => i₁ (x t)) fun s => i₀ (w s)) (S.G.law j m) := funext hAevalIdentity_61
    rw [e']
    exact h
  obtain ⟨c', hc', hUy⟩ := hSubEqHydef.existsAlgebraMapRange hPosIdentity_2
  have hDifferentiableAtIdentity : ∀ m, mvPolynomialEval_47 (Λ m) / mvPolynomialEval_47 (Λ b) = κ (ζ m / ζ b) := fun m => by
    rw [← hyc, congrFun hUy m, congrFun hUy b]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hc']
  have hQdisj : mvPolynomialEval_47 Q = 0 := by
    rw [key M mvPolynomialEval_47 hAlgebraMapIdentity_137 (DifferentiableAtMatrixCondition.restrictScalars S.k) (fun t => by simpa [mvPolynomialEval_47] using hHomogeneous_28 t)
      (fun s => by simpa [mvPolynomialEval_47] using hValueNonneg_123 (w s)) hMb]
    simp only [hDifferentiableAtIdentity]
    have hcoverAdm : ∀ a, mvPolynomialEval_47 (C (v a)) = S.ω.value a b (fun m => κ (ζ m / ζ b)) (DifferentiableAtMatrixCondition.restrictScalars S.k) :=
      fun a => by rw [hvalImpl a]; simp [mvPolynomialEval_47, v]
    simp only [hcoverAdm]
    rw [← valueIdentity_28 S.homogeneous Φ hb hValueNeZero_28 d hd κ (DifferentiableAtMatrixCondition.restrictScalars S.k) l, sub_self, mul_zero]
  have hLogLeJ := hSLImpl Q hQdisj
  rw [key L mvPolynomialEval_46 algebraMapCoordBlowupChartRing (D.restrictScalars S.k) (fun t => by simp [mvPolynomialEval_46]) (fun s => by simp [mvPolynomialEval_46])
    (by rw [hcb]; exact hc)] at hLogLeJ
  have hxq : ∀ m, mvPolynomialEval_46 (Λ m) / mvPolynomialEval_46 (Λ b) = x m := fun m => by
    rw [hArithmeticFunctionIdentity, hcb, mul_div_cancel_left₀ _ hc]
  simp only [hxq] at hLogLeJ
  rcases mul_eq_zero.1 hLogLeJ with h | h
  · exact absurd ((pow_eq_zero_iff (by omega)).1 h) (by rw [hcb]; exact hc)
  · rw [sub_eq_zero] at h
    simpa [mvPolynomialEval_46, v] using h

end Corollaries.LogCotangent.GCondition_10
