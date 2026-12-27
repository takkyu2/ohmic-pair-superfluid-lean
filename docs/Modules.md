# Module Architecture and Provenance

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md)

This document maps all **615** Lean source files in the repository
(`Challenge.lean`, `Solution.lean`, `Axioms.lean`, `scripts/Interface.lean`,
63 `QXY/` modules, and 548 `Ohmic/` modules) and records the exact provenance
of the files adapted from the companion Apache-2.0 library
[`quantum-bkt-lean`](https://github.com/takkyu2/quantum-bkt-lean)
([Zenodo](https://doi.org/10.5281/zenodo.25569339)).

## 1. Entry points and verification scripts (4 Lean files)

* [`Challenge.lean`](../Challenge.lean) (999 physical lines, 60,251 bytes):
  standalone `Mathlib`-only specification of all three microscopic models and
  all 28 public theorem statements in `Ohmic.Results`.
* [`Solution.lean`](../Solution.lean) (417 physical lines, 25,379 bytes):
  top-level proof assembly for all 28 targets in `Ohmic.Results`, importing
  only `Mathlib` and 18 top-level `Ohmic.*` modules (never `Challenge.lean`).
* [`Axioms.lean`](../Axioms.lean) (32 lines): `#print axioms` audit script
  covering all 28 public targets.
* [`scripts/Interface.lean`](../scripts/Interface.lean) (190 lines): local
  pre-export interface auditor adapted from
  `quantum-bkt-lean/scripts/Interface.lean` (never imported by any proof).

## 2. Verbatim upstream `QXY/` infrastructure (63 modules)

The 63 modules in [`QXY/`](../QXY/) are **byte-for-byte identical** copies of
`QXY/ChannelSource.lean` and its transitive local dependencies from the
companion Apache-2.0 repository
[`quantum-bkt-lean`](https://github.com/takkyu2/quantum-bkt-lean) at commit
`df28ba81f88ecdfb5dec920e24060fa5fd73487a` (Zenodo Concept DOI
[`10.5281/zenodo.25569339`](https://doi.org/10.5281/zenodo.25569339)). They
provide the two-dimensional integer-current translation engine and semiconvex
bond-weight calculus used solely for the 2D algebraic lower bound in the grand
canonical pair-order stage; no quantum XY phase-transition theorem is imported:

`QXY/Basin.lean`, `QXY/Begin.lean`, `QXY/Broad.lean`, `QXY/Bundle.lean`,
`QXY/Certify.lean`, `QXY/ChannelSource.lean`, `QXY/Channels.lean`,
`QXY/ClockKernel.lean`, `QXY/Conditional.lean`, `QXY/Constraint.lean`,
`QXY/Coordinate.lean`, `QXY/Curl.lean`, `QXY/CurrentSym.lean`,
`QXY/DifferenceLaw.lean`, `QXY/DiskCost.lean`, `QXY/Dual.lean`,
`QXY/Earned.lean`, `QXY/ExpectedCost.lean`, `QXY/Fan.lean`,
`QXY/Flatten.lean`, `QXY/Geometry.lean`, `QXY/GridMean.lean`,
`QXY/History.lean`, `QXY/Islands.lean`, `QXY/Locked.lean`,
`QXY/LogSpline.lean`, `QXY/LongRow.lean`, `QXY/Mean.lean`,
`QXY/Model.lean`, `QXY/NextDisk.lean`, `QXY/OpenChannels.lean`,
`QXY/PatchGrid.lean`, `QXY/Pegs.lean`, `QXY/PhaseBalance.lean`,
`QXY/PhaseGame.lean`, `QXY/Plane.lean`, `QXY/Plates.lean`,
`QXY/PositiveGain.lean`, `QXY/Price.lean`, `QXY/Primitive.lean`,
`QXY/Pulse.lean`, `QXY/Push.lean`, `QXY/RayScale.lean`, `QXY/Release.lean`,
`QXY/Reserve.lean`, `QXY/Roads.lean`, `QXY/RollMoment.lean`,
`QXY/Shortcut.lean`, `QXY/Slope.lean`, `QXY/Soft.lean`,
`QXY/SourcePath.lean`, `QXY/Sparse.lean`, `QXY/SplitPhase.lean`,
`QXY/Stage.lean`, `QXY/Survival.lean`, `QXY/TargetShift.lean`,
`QXY/Ticket.lean`, `QXY/Trim.lean`, `QXY/UnitFlux.lean`,
`QXY/UnitGame.lean`, `QXY/Wave.lean`, `QXY/Weights.lean`,
`QXY/Wide.lean`.

## 3. Original `Ohmic/` library (548 modules)

All 548 modules in [`Ohmic/`](../Ohmic/) are new to this repository, with one
localized adaptation: [`Ohmic/Cycle.lean`](../Ohmic/Cycle.lean) adapts
`QXY/CycleTrace.lean`, `QXY/Twin.lean` (`pair_list`, `cycle_pair`),
`QXY/Slots.lean`, and `QXY/ExtraSlot.lean` from `quantum-bkt-lean` to a general
commutative semiring of coefficients. Every `Ohmic/` module is listed below by
its primary namespace and mathematical role.

### 3.1 Core definitions, bath measures, and driven oscillator trace (34 modules)

* **Scalar instances, bounded measurability, and bath kernels (5):**
  `Scalars`, `Bounded`, `Oscillator`, `Spectrum`, `Bath`.
* **Canonical worldline definitions (5):**
  `Worldline`, `Model`, `Measurements`, `Rate`, `Conservation`.
* **Driven harmonic oscillator evolution and continuum trace (24, `Ohmic.Level`):**
  `LevelAction`, `LevelBalance`, `LevelBath`, `LevelBinomial`,
  `LevelContraction`, `LevelCost`, `LevelEdge`, `LevelElements`, `LevelEnergy`,
  `LevelEvol`, `LevelGrowth`, `LevelLadder`, `LevelMatrix`, `LevelMix`,
  `LevelSafe`, `LevelSeries`, `LevelSolution`, `LevelSource`, `LevelSplit`,
  `LevelTrace`, `LevelTriangle`, `LevelUnique`, `LevelVacuum`, `LevelWorld`.

### 3.2 Winding Gram matrices, reflection positivity, drag, and counterwinding (79 modules)

* **Winding sectors, particle–hole conjugation, and thermal binding (4):**
  `Winding`, `Hole`, `Common`, `NonBinding`.
* **Gaussian Gram forms, countable time sampling, and recognition (7):**
  `Gaussian`, `Recognition`, `TraceStrict`, `DetectAverage`, `Arcs`, `Radical`,
  `Sample`.
* **Combinatorial reachability (5):**
  `Reach`, `RouteBounce`, `RouteFill`, `RouteOrder`, `RouteSteps`.
* **Principal sections, time reversal, Fourier series, drag, and matched potentials (20):**
  `WindMatrix`, `WindPrincipal`, `ReverseClock`, `ReverseGram`, `ReverseLine`,
  `ReverseMix`, `RecoverMean`, `WindAngles`, `WindCounter`, `WindDrag`,
  `WindFree`, `WindMixed`, `WindPersist`, `WindPositive`, `WindSeries`,
  `WindTwist`, `WindTwistCS`, `MatchedBounds`, `MatchedCommon`, `MatchedTrace`.
* **Dyadic imaginary-time reflection and all-angle positivity (43, `Ohmic.Slice` & `Ohmic.Mirror`):**
  `SliceAction`, `SliceAllocate`, `SliceAppend`, `SliceAssign`, `SliceBound`,
  `SliceCount`, `SliceEnergy`, `SliceFill`, `SliceHermitian`, `SliceLower`,
  `SliceMatrix`, `SlicePower`, `SliceSeries`, `SliceTape`, `SliceTerm`,
  `SliceTrace`; `MirrorAmplitude`, `MirrorAverage`, `MirrorCeiling`,
  `MirrorContinuum`, `MirrorCost`, `MirrorCovariance`, `MirrorCross`,
  `MirrorDiagonal`, `MirrorDominated`, `MirrorExpand`, `MirrorField`,
  `MirrorFixed`, `MirrorHermitian`, `MirrorInfluence`, `MirrorKernel`,
  `MirrorLower`, `MirrorMarker`, `MirrorPairScan`, `MirrorProduct`,
  `MirrorRegular`, `MirrorReport`, `MirrorScan`, `MirrorSquare`, `MirrorTapes`,
  `MirrorTrace`, `MirrorValue`, `MirrorWords`.

### 3.3 Bosonic Fock forms, Friedrichs operators, two-particle binding, and hard-core pairing (153 modules)

* **Symmetric Wiener–Fock chaos representation and core density (22, `Ohmic.Fock.Chaos`):**
  `ChaosAction`, `ChaosBand`, `ChaosBasis`, `ChaosCode`, `ChaosCoefficients`,
  `ChaosCore`, `ChaosExchange`, `ChaosFixed`, `ChaosInner`, `ChaosMixed`,
  `ChaosNorm`, `ChaosPackets`, `ChaosPicked`, `ChaosPolar`, `ChaosPower`,
  `ChaosProduct`, `ChaosSample`, `ChaosShuffle`, `ChaosSource`, `ChaosSum`,
  `ChaosTests`, `ChaosUnique`.
* **Self-adjoint Friedrichs operators and closed contact windows (21, `Ohmic.Fock.Friedrichs`):**
  `FormClosable`, `FormCoercive`, `FormContact`, `FormData`, `FormGraph`,
  `FormHamiltonian`, `FormHard`, `FormOperator`, `FormPair`, `FormResolvent`,
  `FormSpace`, `FormSpectrum`, `FormSupport`, `FormTilt`, `FormWindow`,
  `HeatApprox`, `HeatLimit`, `KernelInclusion`, `KernelSpace`, `ModeCompact`,
  `ModeLowest`.
* **General-reservoir reflection comparison and non-binding boundary (14):**
  `SpinBounds`, `SpinForm`, `SpinKinetic`, `SpinPair`, `SpinParity`,
  `SpinShift`, `ReflectBounds`, `ReflectDiag`, `ReflectFlow`, `ReflectJump`,
  `ReflectRate`, `Boundary`, `Domination`, `BindingSlope`.
* **Coherent forms, frequency splitting, Laplace moments, and two-particle binding (55):**
  `Approximately`, `ArrayCore`, `Band`, `Binding`, `Channel`, `Cloud`,
  `Contact`, `Deficit`, `Dressed`, `Effective`, `Estimate`, `Excess`, `Flow`,
  `FlowBounds`, `Gap`, `Grid`, `Growth`, `Harmonic`, `Heat`, `Integer`,
  `InverseMoment`, `Iterates`, `Kinetic`, `Lattice`, `Local`, `Loss`, `Lower`,
  `LowerError`, `MinSectors`, `MomentDilation`, `MomentEnvelope`, `MomentLimit`,
  `Moments`, `Network`, `Nodes`, `Order`, `Packets`, `Pair`, `Positive`,
  `PowerLaw`, `RegionSplit`, `Resolvent`, `Return`, `Sharp`, `Spin`, `Split`,
  `Square`, `Step`, `SystemForm`, `Transfer`, `Translate`, `Trial`, `Uniform`,
  `Upper`, `UpperError`.
* **Canonical species-wise hard-core many-body pairing and saturation (41, `Ohmic.Fock.Hard`):**
  `HardAdd`, `HardBlocks`, `HardBond`, `HardBonus`, `HardCore`, `HardCover`,
  `HardDamp`, `HardDelete`, `HardDilute`, `HardDuplicate`,
  `HardFactor`, `HardFlat`, `HardGain`, `HardLocal`, `HardMatching`,
  `HardMean`, `HardMixed`, `HardNeutral`, `HardOptimal`, `HardPaired`,
  `HardParity`, `HardParticle`, `HardPieces`, `HardPush`, `HardQuarter`,
  `HardRepel`, `HardReservoir`, `HardResponse`, `HardRows`, `HardSaturation`,
  `HardScale`, `HardSectors`, `HardSeparate`, `HardSignSwap`, `HardSigning`,
  `HardTiles`, `HardTotal`, `HardTranslations`, `HardTrial`, `HardTurn`,
  `HardUniform`.

### 3.4 Grand canonical pair superfluidity and high-temperature disorder (282 modules)

* **Low-temperature single-well Bose expansion, edge-clock comparison, 3D ODLRO, 2D BKT order, and stiffnesses (256):**
  `Cycle` (adapted cyclic matrix contraction), `CapWindow`, `CapHopping`,
  `CapPhase`, `CapTrace`, `PlaneDiverge`, `PlaneRow`, and the 249 `Ohmic.Phase`
  modules: `Activity`, `Allocation`, `Allowance`, `AnalyticWindow`,
  `AngleLimit`, `Arrows`, `Averages`, `Axes`, `Backward`, `BadWalk`, `Balance`,
  `Barrier`, `Bernoulli`, `Bessel`, `Block`, `Bose`, `BoseAction`, `BoseBand`,
  `BoseCorrelation`, `BoseLaw`, `BoseLower`, `BoseMass`, `BoseMix`,
  `BosePhase`, `BoseSector`, `BoseTrace`, `BoseUpper`, `BoseWinding`,
  `BoundaryFlow`, `Boxes`, `Bridge`, `Calibrate`, `Calor`, `CappedLoss`,
  `Ceiling`, `Chain`, `Characteristic`, `ChargedPath`, `Choices`, `Chord`,
  `ChordLimit`, `Chronology`, `Coarse`, `Coefficient`, `Coin`, `Compare`,
  `ComplexRatio`, `Condition`, `Continuum`, `Contract`, `Counterflow`, `Cover`,
  `Crowd`, `Cube`, `CubicOrder`, `CutCurrent`, `Delay`, `Device`, `Diagonal`,
  `Dilution`, `Discrepancy`, `Distance`, `Doublet`, `Dressing`, `Driven`,
  `DualRead`, `Dyadic`, `Elastic`, `Elements`, `Endpoints`, `Enumerate`,
  `Escape`, `EvenDisk`, `EventCurrent`, `EventMass`, `Exchange`, `Excursion`,
  `Exponential`, `Fare`, `Filling`, `FixedHamiltonian`, `Flatness`, `Floor`,
  `Fourier`, `Frame`, `FreeTwist`, `Funds`, `Gas`, `Gauge`, `Generator`,
  `Ginibre`, `GridCurrent`, `Guard`, `HeatBudget`, `HeatMix`,
  `HeatParameters`, `HeatScheme`, `Height`, `Helicity`, `Hidden`, `High`,
  `IdleGas`, `Independent`, `Insertion`, `Intervals`, `Itinerary`, `Joint`,
  `Kernel`, `Labels`, `Laplace`, `LayerWalk`, `LiftCut`, `LiftPair`,
  `LocalBose`, `Machine`, `March`, `Marginal`, `Matter`, `Mesh`, `MeshLoss`,
  `MirrorTime`, `MomentCompare`, `MomentTail`, `Necessary`, `NoTies`, `Normalize`,
  `Observables`, `Occupation`, `Odds`, `OddsBound`, `Offer`, `OrderLaws`,
  `Orientation`, `Overlay`, `Pacing`, `Packing`, `Paint`, `PairOrder`,
  `Pairing`, `Parity`, `PatchMean`, `Peel`, `Peierls`, `Period`, `Pinning`,
  `Planar`, `PlanarPair`, `PlaneDiff`, `Planes`, `PointLimit`, `PoissonSum`,
  `Polymer`, `Ports`, `Positions`, `Posterior`, `Power2`, `Prefixes`,
  `Pressure`, `Probe`, `Products`, `Profile2`, `ProtectMass`, `Protection`,
  `PulseChar`, `PulseLower`, `Quadrature`, `Quantize`, `Quotient`, `Radial`,
  `Rare`, `Rates`, `Readout`, `RealSum`, `Recipe`, `Region`, `Register`,
  `Regroup`, `Resample`, `Reserve`, `Residues`, `Response`, `Retain`,
  `Retarded`, `Sampling`, `Sandwich`, `Scalar`, `Scale`, `Scatter`, `Scheme`,
  `Script`, `SeamPosition`, `SeamWork`, `Selection`, `Series`, `Shade`,
  `SheetPrice`, `Shells`, `Shield`, `Shuffle`, `Sieve`, `Simultaneous`, `Slab`,
  `Slope`, `Spatial`, `SpatialMean`, `Species`, `Splitting`, `SquareCost`,
  `Stack`, `StackBound`, `Star`, `StartLabel`, `Stiff`, `Straddle`, `Stretch`,
  `Stroke`, `Subdivide`, `Substrate`, `Superfluid`, `Supply`, `TagsOrder`,
  `Tails`, `Tariff`, `Temperature`, `ThermalSite`, `Thermostat`, `Thin`,
  `Ticks`, `TiltBound`, `TiltSize`, `Timetable`, `TraceMarks`, `TraceSite`,
  `TriangleSum`, `Twice`, `Twin`, `Twist`, `Typical`, `UniformCube`,
  `UniformShadow`, `VaryCost`, `Visit`, `Well`, `WellBounds`, `WellScaled`,
  `WellSum`, `WellWindow`, `Window`, `Zones`.
* **High-temperature exponential disorder (26, `Ohmic.Phase.Clock.Dyson.Hot`):**
  `HotActivity`, `HotBase`, `HotChannel`, `HotClock`, `HotCompare`, `HotCost`,
  `HotDecay`, `HotDisorder`, `HotEvent`, `HotExtra`, `HotForce`, `HotIdle`,
  `HotLimit`, `HotLocal`, `HotRaise`, `HotRate`, `HotRows`, `HotSeam`,
  `HotSource`, `HotSquare`, `HotStart`, `HotSum`, `HotTail`, `HotTemperature`,
  `HotVariance`, `HotWalk`.
