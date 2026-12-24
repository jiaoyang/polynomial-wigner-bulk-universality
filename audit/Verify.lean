import PolynomialWigner_Paper
import Lean.Util.CollectAxioms

/-! Run with lake env lean audit/Verify.lean from the project root.
Check axiom closures and follow proof values inside the three project
namespaces. Report reachability between all the recorded declarations. -/
open Lean in
set_option maxHeartbeats 80000000 in
run_cmd do
  let env ← getEnv
  let roots := #[`PolynomialWigner.Paper45.levelInvariant,
    `PolynomialWigner.Paper45.noCommonKernel,
    `PolynomialWigner.Paper45.minimalExists,
    `PolynomialWigner.Paper45.schurIdentities,
    `PolynomialWigner.Paper45.physicalMDE,
    `PolynomialWigner.Paper45.boundaryValues,
    `PolynomialWigner.Paper45.twoPoint,
    `PolynomialWigner.Paper45.genericR,
    `PolynomialWigner.Paper45.irreducibleS,
    `PolynomialWigner.Paper45.detIdentity,
    `PolynomialWigner.Paper45.freeBertini,
    `PolynomialWigner.Paper45.genericAtoms,
    `PolynomialWigner.Paper45.allSizeNilpotence,
    `PolynomialWigner.Paper45.normalizedIrreducible,
    `PolynomialWigner.Paper45.genericRS,
    `PolynomialWigner.Paper45.oneLaw,
    `PolynomialWigner.Paper45.defectIdentities,
    `PolynomialWigner.Paper45.priorBounds,
    `PolynomialWigner.Paper45.covarianceIdentities,
    `PolynomialWigner.Paper45.chainBounds,
    `PolynomialWigner.Paper45.derivativeCuts,
    `PolynomialWigner.Paper45.productParity,
    `PolynomialWigner.Paper45.entryRemainder,
    `PolynomialWigner.Paper45.higherCumulants,
    `PolynomialWigner.Paper45.fluctuationMoment,
    `PolynomialWigner.Paper45.twoLaw,
    `PolynomialWigner.Paper45.regularHS,
    `PolynomialWigner.Paper45.regularMean,
    `PolynomialWigner.Paper45.regularCoordinates,
    `PolynomialWigner.Paper45.globalOverlaps,
    `PolynomialWigner.Paper45.weakQUE,
    `PolynomialWigner.Paper45.microBounds,
    `PolynomialWigner.Paper45.schwingerDyson,
    `PolynomialWigner.Paper45.profile,
    `PolynomialWigner.Paper45.quadraticReduction,
    `PolynomialWigner.Paper45.spectralCorrections,
    `PolynomialWigner.Paper45.corrections,
    `PolynomialWigner.Paper45.loopRate,
    `PolynomialWigner.Paper45.characterization,
    `PolynomialWigner.Paper45.regularEnergy,
    `PolynomialWigner.Paper45.bulk,
    `PolynomialWigner.Paper45.genericDetIdentity,
    `PolynomialWigner.Paper45.absoluteIrreducible,
    `PolynomialWigner.Paper45.polynomialCertificate,
    `PolynomialWigner.Paper45.Incidence.divisorAnalysis,
    `PolynomialWigner.Paper45.Incidence.pathDichotomy,
    `PolynomialWigner.Paper45.realCompression,
    `PolynomialWigner.Paper45.projectedSymmetry,
    `PolynomialWigner.Paper45.characterizationUniform,
    `PolynomialWigner.Paper45.basisWindow,
    `PolynomialWigner.Paper45.vanishing_of_rate,
    `PolynomialWigner.Paper45.Micro.correction,
    `PolynomialWigner.Paper45.Profiles.reduction,
    `PolynomialWigner.Paper45.gapMean,
    `PolynomialWigner.Paper45.signedStripBound,
    `PolynomialWigner.Paper45.uniformControl,
    `PolynomialWigner.Paper45.assembleTwoPoint,
    `PolynomialWigner.Paper45.gueContraction,
    `PolynomialWigner.Paper45.transposeContraction,
    `PolynomialWigner.Paper45.orderedTracePair,
    `PolynomialWigner.Paper45.covariancePair,
    `PolynomialWigner.Paper45.Cycle.parity,
    `PolynomialWigner.Paper45.cycleGain,
    `PolynomialWigner.Paper45.higherBound,
    `PolynomialWigner.Paper45.momentIdentity,
    `PolynomialWigner.Paper45.leadingMean,
    `PolynomialWigner.Paper45.momentCore,
    `PolynomialWigner.Paper45.sourceEvent,
    `PolynomialWigner.Paper45.twoEvent,
    `PolynomialWigner.Paper45.meanStrip,
    `PolynomialWigner.Paper45.windowError_eq_sum,
    `PolynomialWigner.Paper45.actualWindowError_le,
    `PolynomialWigner.Paper45.windowMean,
    `PolynomialWigner.Paper45.Intensity.stationary,
    `PolynomialWigner.Paper45.Intensity.factorValue,
    `PolynomialWigner.Paper45.sineMeanMeasure,
    `PolynomialWigner.Paper45.sineIntensity,
    `PolynomialWigner.Paper45.characterizationWithIntensity,
    `PolynomialWigner.Paper45.physicalLoops,
    `PolynomialWigner.Paper45.bulkWithIntensity,
    `PolynomialWigner.Paper45.replacementDisk,
    `PolynomialWigner.Paper45.radius_small,
    `PolynomialWigner.Paper45.directions,
    `PolynomialWigner.Paper45.physicalBoundary,
    `PolynomialWigner.Paper45.regularGramLaw]
  let banned := #[`PolynomialWigner.polynomial_wigner_theorem_1_4,
    `PolynomialWigner.polynomial_wigner_theorem_1_5,
    `PolynomialWigner.noncomposite_bulk_universality,
    `PolynomialWigner.WignerInput.minimal_approximateHierarchy,
    `PolynomialWigner.WignerInput.polynomialSchur_approximateHierarchy,
    `PolynomialWigner.mesoscopicOverlapMaximum_stochasticallyDominated]
  for root in roots do
    let some (.thmInfo _) := env.find? root | throwError "Not a theorem {root}"
    let ax ← collectAxioms root
    for a in ax do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {root}"
    let mut todo := #[root]
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some info := env.find? n | throwError "Unknown {n}"
      let some v := info.value? | continue
      for dep in v.getUsedConstants do
        let track := match env.getModuleIdxFor? dep with
          | none => true
          | some idx =>
            let m := env.header.moduleNames[idx.toNat]!
            (`PolynomialWigner_Paper).isPrefixOf m || (`PolynomialWigner).isPrefixOf m ||
              (`BourgadeHuang).isPrefixOf m
        if track && !seen.contains dep then todo := todo.push dep
    for n in banned do
      if seen.contains n then throwError "Legacy shortcut {n} in {root}"
    let reach := roots.filter (fun n => n != root && seen.contains n)
    logInfo m!"AUDIT|{root}|{ax}|{seen.size}|{reach}"
    if root == `PolynomialWigner.Paper45.bulk then
      for n in #[`BourgadeHuang.RationalBulk.sineBetaAnchoredLaw_unique,
          `PolynomialWigner.Paper45.genericRS,`PolynomialWigner.Paper45.regularEnergy,
          `PolynomialWigner.Paper45.loopRate,`PolynomialWigner.Paper45.characterization,
          `PolynomialWigner.Paper45.schwingerDyson,`PolynomialWigner.Paper45.weakQUE,
          `PolynomialWigner.Paper45.corrections,`PolynomialWigner.Paper45.quadraticReduction,
          `PolynomialWigner.Paper45.momentCore,
          `PolynomialWigner.Paper45.higherBound,
          `PolynomialWigner.Paper45.twoEvent,
          `PolynomialWigner.Paper45.meanStrip,
          `PolynomialWigner.Paper45.assembleTwoPoint,
          `PolynomialWigner.Paper45.windowMean,
          `PolynomialWigner.Paper45.entryRemainder,
          `PolynomialWigner.Paper45.Incidence.divisorAnalysis,
          `PolynomialWigner.Paper45.Incidence.pathDichotomy,
          `PolynomialWigner.Paper45.realCompression,
          `PolynomialWigner.Paper45.projectedSymmetry] do
        unless seen.contains n do throwError "Missing proof dependency {n}"
    if root == `PolynomialWigner.Paper45.bulkWithIntensity then
      for n in #[`PolynomialWigner.Paper45.bulk, `PolynomialWigner.Paper45.sineIntensity,
          `PolynomialWigner.Paper45.Intensity.stationary, `PolynomialWigner.Paper45.Intensity.factorValue] do
        unless seen.contains n do throwError "Missing normalization dependency {n}"
