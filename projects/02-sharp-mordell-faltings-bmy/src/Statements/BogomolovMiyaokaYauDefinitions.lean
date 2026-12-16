import Statements.BogomolovMiyaokaYau
import P.ArithmeticMiyaokaYau.NodalCharts.ComputableBounds2
import P.ArithmeticMiyaokaYau.NodalCharts.GlobalModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace EqRestrictBoundsWithTheory

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain

theorem bogomolovMiyaokaYauEqArithmetic_13 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.formsOn = @Arithmetic.SmoothCurve.formsOn := rfl
theorem bogomolovMiyaokaYauEqArithmetic_12 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.constants = @Arithmetic.SmoothCurve.constants := rfl
theorem bogomolovMiyaokaYauEqArithmetic_30 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.localRing = @Arithmetic.SmoothCurve.localRing := rfl
theorem bogomolovMiyaokaYauEqArithmetic_7 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.power = @Arithmetic.SmoothCurve.power := rfl
theorem bogomolovMiyaokaYauEqArithmetic_17 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.pluriformsOn = @Arithmetic.SmoothCurve.pluriformsOn := rfl
theorem bogomolovMiyaokaYauEqArithmetic_26 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.HasValue = @Arithmetic.SmoothCurve.HasValue := rfl
theorem bogomolovMiyaokaYauEqArithmetic_20 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.jacobianWith = @Arithmetic.SmoothCurve.jacobianWith := rfl
theorem bogomolovMiyaokaYauEqArithmetic_8 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsDualising = @Arithmetic.SmoothCurve.IsDualising := rfl
theorem bogomolovMiyaokaYauEqArithmetic_6 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsNodal = @Arithmetic.SmoothCurve.IsNodal := rfl
theorem bogomolovMiyaokaYauEqArithmetic_15 : @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.PlaneRing = @Arithmetic.SmoothCurve.PlaneRing := rfl
theorem bogomolovMiyaokaYauEqArithmetic_25 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsChart = @Arithmetic.Parshin.SchemeSetting.IsChart := rfl
theorem bogomolovMiyaokaYauEqArithmetic_5 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.wedgeIndex = @Arithmetic.Parshin.SchemeSetting.wedgeIndex := rfl
theorem bogomolovMiyaokaYauEqArithmetic_22 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeRing = @Arithmetic.Parshin.SchemeSetting.NodeRing := rfl
theorem bogomolovMiyaokaYauEqArithmetic_27 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsNode = @Arithmetic.Parshin.SchemeSetting.IsNode := rfl
theorem bogomolovMiyaokaYauEqArithmetic_16 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsThick = @Arithmetic.Parshin.SchemeSetting.IsThick := rfl
theorem bogomolovMiyaokaYauEqArithmetic_23 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.Node = @Arithmetic.Parshin.SchemeSetting.Node := rfl
theorem bogomolovMiyaokaYauEqArithmetic_29 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.Local = @Arithmetic.Parshin.SchemeSetting.Local := rfl
theorem bogomolovMiyaokaYauEqArithmetic_19 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.rho = @Arithmetic.Parshin.SchemeSetting.rho := rfl
theorem bogomolovMiyaokaYauEqArithmetic_24 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nodeSum = @Arithmetic.Parshin.SchemeSetting.nodeSum := rfl

variable {F : Type} [Field F]

def up (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) : Arithmetic.SmoothCurve F :=
  @Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

def down (C : Arithmetic.SmoothCurve F) : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F :=
  @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

theorem up_down (C : Arithmetic.SmoothCurve F) : up (down C) = C := rfl
theorem down_up (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F) : down (up C) = C := rfl

theorem fieldEqCorollaries {p : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F → Prop} {q : Arithmetic.SmoothCurve F → Prop} (h : ∀ C, p C ↔ q (up C)) :
    (∀ C, p C) ↔ ∀ C, q C :=
  ⟨fun H C => (h (down C)).mp (H (down C)), fun H C => (h C).mpr (H (up C))⟩

theorem iffDown {p : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F → Prop} {q : Arithmetic.SmoothCurve F → Prop} (h : ∀ C, p C ↔ q (up C)) :
    (∃ C, p C) ↔ ∃ C, q C :=
  ⟨fun ⟨C, H⟩ => ⟨_, (h C).mp H⟩, fun ⟨C, H⟩ => ⟨down C, (h _).mpr H⟩⟩

section
variable (C : BogomolovMiyaokaYau.Arithmetic.SmoothCurve F)

theorem formsIdentity_6 : C.forms = (up C).forms := rfl
theorem genusIdentity_4 : C.genus = (up C).genus := rfl
theorem pluriformsEqSubmoduleField : C.pluriforms = (up C).submoduleField_3 := rfl
theorem massIdentity_2 : C.mass = (up C).mass := rfl
theorem eq_restrict : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.restrict F _ C = @Arithmetic.Parshin.SchemeSetting.restrictImpl F _ (up C) := rfl
theorem bogomolovMiyaokaYauEqArithmetic_2 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsGenerator F _ C = @Arithmetic.Parshin.SchemeSetting.MonicSubalgebraMetricCondition F _ (up C) := rfl
theorem bogomolovMiyaokaYauEqArithmetic : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.integral F _ C = @Arithmetic.Parshin.SchemeSetting.integral F _ (up C) := rfl
theorem bogomolovMiyaokaYauEqArithmetic_28 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.wedgeNorm F _ C = @Arithmetic.Parshin.SchemeSetting.wedgeNorm F _ (up C) := rfl
theorem bogomolovMiyaokaYauEqArithmetic_18 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalSections F _ C = @Arithmetic.Parshin.SchemeSetting.submoduleField F _ (up C) := rfl
theorem bogomolovMiyaokaYauEqArithmetic_11 {E : Type} [Field E] [Algebra F E] (C' : BogomolovMiyaokaYau.Arithmetic.SmoothCurve E) :
    @BogomolovMiyaokaYau.Arithmetic.SmoothCurve.IsBaseChange F _ C E _ _ C' = @Arithmetic.SmoothCurve.IsPullbackSpecCondition F _ (up C) E _ _ (up C') := rfl

theorem bogomolovMiyaokaYauEqArithmetic_14 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsModel F _ C = @Arithmetic.Parshin.SchemeSetting.IsModel F _ (up C) := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

theorem bogomolovMiyaokaYauEqArithmetic_3 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsFrame F _ C = @Arithmetic.Parshin.SchemeSetting.IsFrame F _ (up C) := by
  funext
  exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

theorem bogomolovMiyaokaYauEqArithmetic_21 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable F _ C = @Arithmetic.Parshin.SchemeSetting.IsStable F _ (up C) := by
  funext
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.IsStable Arithmetic.Parshin.SchemeSetting.IsStable
  rewrite [bogomolovMiyaokaYauEqArithmetic_14 C]
  rfl

variable [NumberField F]

theorem bogomolovMiyaokaYauEqArithmetic_9 : @BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.detDegree F _ _ C = @Arithmetic.Parshin.SchemeSetting.detDegree F _ _ (up C) := rfl

theorem bogomolovMiyaokaYauEqArithmetic_10 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nu C = Arithmetic.Parshin.SchemeSetting.nu (up C) := by
  funext l
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.nu Arithmetic.Parshin.SchemeSetting.nu
  rewrite [bogomolovMiyaokaYauEqArithmetic_14 C]
  rfl

theorem bogomolovMiyaokaYauEqArithmetic_4 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau C = Arithmetic.Parshin.SchemeSetting.tau (up C) := by
  funext l
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.tau Arithmetic.Parshin.SchemeSetting.tau
  rewrite [bogomolovMiyaokaYauEqArithmetic_14 C]
  rfl

end

theorem bogomolovMiyaokaYauIffArithmetic_3 (g d : ℕ) (ε A : ℝ) : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.BoundsWith g d ε A ↔ Arithmetic.Parshin.SchemeSetting.BoundsWith g d ε A := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.BoundsWith Arithmetic.Parshin.SchemeSetting.BoundsWith BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForCurves Arithmetic.Parshin.SchemeSetting.ForCurves
  refine forall₂_congr fun F E => forall₅_congr fun _ _ _ _ _ => fieldEqCorollaries fun C => fieldEqCorollaries fun C' => ?_
  try beta_reduce
  rewrite [bogomolovMiyaokaYauEqArithmetic_21 C', bogomolovMiyaokaYauEqArithmetic_3 C', bogomolovMiyaokaYauEqArithmetic_9 C', bogomolovMiyaokaYauEqArithmetic_10 C, bogomolovMiyaokaYauEqArithmetic_4 C, genusIdentity_4 C, bogomolovMiyaokaYauEqArithmetic_24]
  exact Iff.rfl

theorem bogomolovMiyaokaYauIffArithmetic_6 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds ↔ Arithmetic.Parshin.SchemeSetting.ComputableBounds := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ComputableBounds Arithmetic.Parshin.SchemeSetting.ComputableBounds
  refine exists_congr fun A => and_congr Iff.rfl ?_
  exact forall₄_congr fun g d n ε => imp_congr Iff.rfl (imp_congr Iff.rfl (bogomolovMiyaokaYauIffArithmetic_3 g d ε _))

theorem bogomolovMiyaokaYauIffArithmetic_2 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities ↔ Arithmetic.Parshin.SchemeSetting.SectionIdentities := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.SectionIdentities Arithmetic.Parshin.SchemeSetting.SectionIdentities BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForModels Arithmetic.Parshin.SchemeSetting.ForModels
  refine forall₃_congr fun E _ _ => fieldEqCorollaries fun C => ?_
  try beta_reduce
  rewrite [bogomolovMiyaokaYauEqArithmetic_14 C]
  exact Iff.rfl

theorem bogomolovMiyaokaYauIffArithmetic_8 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities ↔ Arithmetic.Parshin.SchemeSetting.DegreeIdentities := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.DegreeIdentities Arithmetic.Parshin.SchemeSetting.DegreeIdentities BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForModels Arithmetic.Parshin.SchemeSetting.ForModels
  refine forall₃_congr fun E _ _ => fieldEqCorollaries fun C => ?_
  try beta_reduce
  rewrite [bogomolovMiyaokaYauEqArithmetic_14 C, bogomolovMiyaokaYauEqArithmetic_3 C, bogomolovMiyaokaYauEqArithmetic_9 C, bogomolovMiyaokaYauEqArithmetic_28 C, bogomolovMiyaokaYauEqArithmetic C, massIdentity_2 C]
  exact Iff.rfl

theorem bogomolovMiyaokaYauIffArithmetic_7 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities ↔ Arithmetic.Parshin.SchemeSetting.NodeIdentities := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.NodeIdentities Arithmetic.Parshin.SchemeSetting.NodeIdentities
  refine forall₂_congr fun E A => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => fieldEqCorollaries fun C => ?_
  try beta_reduce
  rewrite [bogomolovMiyaokaYauEqArithmetic_14 C]
  exact Iff.rfl

theorem bogomolovMiyaokaYauIffArithmetic : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq ↔ Arithmetic.Parshin.SchemeSetting.RankEq := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.RankEq Arithmetic.Parshin.SchemeSetting.RankEq BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.ForCurves Arithmetic.Parshin.SchemeSetting.ForCurves
  refine forall₂_congr fun F E => forall₅_congr fun _ _ _ _ _ => fieldEqCorollaries fun C => fieldEqCorollaries fun C' => ?_
  try beta_reduce
  rewrite [bogomolovMiyaokaYauEqArithmetic_14 C', genusIdentity_4 C]
  exact Iff.rfl

theorem bogomolovMiyaokaYauIffArithmetic_4 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities ↔ Arithmetic.Parshin.SchemeSetting.FibreIdentities := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.FibreIdentities Arithmetic.Parshin.SchemeSetting.FibreIdentities
  refine forall₂_congr fun E A => forall₃_congr fun _ _ _ => forall₃_congr fun _ _ _ => fieldEqCorollaries fun C => ?_
  try beta_reduce
  rewrite [bogomolovMiyaokaYauEqArithmetic_14 C]
  exact Iff.rfl

theorem bogomolovMiyaokaYauIffArithmetic_5 : BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel ↔ Arithmetic.Parshin.SchemeSetting.GlobalModel := by
  unfold BogomolovMiyaokaYau.Arithmetic.Parshin.SchemeSetting.GlobalModel Arithmetic.Parshin.SchemeSetting.GlobalModel
  refine iffDown fun C => ?_
  try beta_reduce
  rewrite [bogomolovMiyaokaYauEqArithmetic_21 C, genusIdentity_4 C]
  exact Iff.rfl

theorem iff : BogomolovMiyaokaYau.Statement ↔
    Arithmetic.Parshin.SchemeSetting.ComputableBounds ∧
    Arithmetic.Parshin.SchemeSetting.SectionIdentities ∧
    Arithmetic.Parshin.SchemeSetting.DegreeIdentities ∧
    Arithmetic.Parshin.SchemeSetting.NodeIdentities ∧
    Arithmetic.Parshin.SchemeSetting.RankEq ∧
    Arithmetic.Parshin.SchemeSetting.FibreIdentities ∧
    Arithmetic.Parshin.SchemeSetting.GlobalModel :=
  and_congr bogomolovMiyaokaYauIffArithmetic_6 <|
  and_congr bogomolovMiyaokaYauIffArithmetic_2 <|
  and_congr bogomolovMiyaokaYauIffArithmetic_8 <|
  and_congr bogomolovMiyaokaYauIffArithmetic_7 <|
  and_congr bogomolovMiyaokaYauIffArithmetic <|
  and_congr bogomolovMiyaokaYauIffArithmetic_4 <|
  bogomolovMiyaokaYauIffArithmetic_5

end EqRestrictBoundsWithTheory

end
