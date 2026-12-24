# Result dependencies in Lean

This diagram includes every numbered result, the 3.11 subclaims and selected shared lemmas. An arrow runs from prerequisite to dependent result. A path through other selected declarations suppresses a redundant arrow. The grey declarations are proved separately from the combined endpoint. Green denotes the two main conclusions.

~~~mermaid
flowchart TD
  n0["2.7 · levelInvariant"]
  n1["2.8 · noCommonKernel"]
  n2["2.9 · minimalExists"]
  n3["2.10 · schurIdentities"]
  n4["3.1 · physicalMDE"]
  n5["3.6 · boundaryValues"]
  n6["3.7 · twoPoint"]
  n7["3.8 · genericR"]
  n8["3.9 · irreducibleS"]
  n9["3.10 · detIdentity"]
  n10["3.11a · freeBertini"]
  n11["3.11b · genericAtoms"]
  n12["3.11c · allSizeNilpotence"]
  n13["3.12 · normalizedIrreducible"]
  n14["3.3 · genericRS"]
  n15["4.1 · oneLaw"]
  n16["4.4 · defectIdentities"]
  n17["4.5 · priorBounds"]
  n18["4.6 · covarianceIdentities"]
  n19["A.2 · chainBounds"]
  n20["A.3 · derivativeCuts"]
  n21["A.4 · productParity"]
  n22["A.1 · entryRemainder"]
  n23["A.5 · higherCumulants"]
  n24["4.7 · fluctuationMoment"]
  n25["4.2 · twoLaw"]
  n26["4.8 · regularHS"]
  n27["4.3 · regularMean"]
  n28["5.1 · regularCoordinates"]
  n29["5.4 · globalOverlaps"]
  n30["5.2 · weakQUE"]
  n31["6.5 · microBounds"]
  n32["6.4 · schwingerDyson"]
  n33["6.6 · profile"]
  n34["6.7 · quadraticReduction"]
  n35["6.8 · spectralCorrections"]
  n36["6.9 · corrections"]
  n37["6.1 · loopRate"]
  n38["6.2 · characterization"]
  n39["6.3 · regularEnergy"]
  n40["1.4 · bulk"]
  n41["physicalBoundary"]
  n42["assembleTwoPoint"]
  n43["genericDetIdentity"]
  n44["twoEvent"]
  n45["meanStrip"]
  n46["directions"]
  n47["covariancePair"]
  n48["momentCore"]
  n49["regularGramLaw"]
  n50["windowError_eq_sum"]
  n51["windowMean"]
  n52["gapMean"]
  n53["physicalLoops"]
  n54["characterizationWithIntensity"]
  n55["sineIntensity"]
  n56["projectedSymmetry"]
  n57["realCompression"]
  n58["basisWindow"]
  n59["replacementDisk"]
  n60["radius_small"]
  n61["Cycle.parity"]
  n62["higherBound"]
  n63["bulkWithIntensity"]
  n64["Intensity.stationary"]
  n65["Intensity.factorValue"]
  n66["sineMeanMeasure"]
  n42 --> n6
  n4 --> n8
  n12 --> n11
  n11 --> n13
  n43 --> n13
  n1 --> n13
  n10 --> n14
  n7 --> n14
  n8 --> n14
  n13 --> n14
  n15 --> n17
  n3 --> n17
  n19 --> n20
  n61 --> n21
  n20 --> n22
  n46 --> n22
  n17 --> n22
  n59 --> n22
  n62 --> n23
  n48 --> n24
  n44 --> n25
  n3 --> n26
  n45 --> n27
  n50 --> n28
  n51 --> n30
  n15 --> n31
  n3 --> n31
  n31 --> n32
  n56 --> n32
  n29 --> n33
  n31 --> n33
  n33 --> n34
  n57 --> n35
  n58 --> n36
  n34 --> n36
  n35 --> n36
  n52 --> n37
  n32 --> n37
  n38 --> n39
  n37 --> n39
  n14 --> n40
  n2 --> n40
  n39 --> n40
  n5 --> n41
  n4 --> n41
  n9 --> n43
  n42 --> n44
  n16 --> n44
  n48 --> n44
  n26 --> n45
  n44 --> n45
  n47 --> n48
  n22 --> n48
  n62 --> n48
  n26 --> n49
  n44 --> n49
  n45 --> n51
  n50 --> n51
  n36 --> n52
  n30 --> n52
  n37 --> n53
  n55 --> n54
  n66 --> n55
  n57 --> n56
  n50 --> n58
  n3 --> n59
  n61 --> n62
  n20 --> n62
  n46 --> n62
  n15 --> n62
  n3 --> n62
  n40 --> n63
  n55 --> n63
  n38 --> n64
  n64 --> n65
  n65 --> n66
  classDef side fill:#e6eaec,color:#314355,stroke:#8e989e
  classDef main fill:#00685a,color:white,stroke:#00685a
  class n0,n5,n6,n18,n21,n23,n24,n25,n27,n28,n41,n49,n53,n54,n60 side
  class n40,n63 main
~~~
