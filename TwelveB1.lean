import TwelveA5

/-! Shared exclusions on the twelve-wire balanced layer.
Every branch uses the full image of the indicated prefix. -/

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace JointLayer
open Packed LastLayer StageCharges

theorem s1956 : Excludes 12 6 26 0x168b1b19696a077a5925574668785624022301 :=
  early validSix 0x168b1b19696a077a5925574668785624022301 0x8b1b19696a077a5925574668785624022301 0 (22,0,1,false,[1]) (by decide +kernel)

theorem s1957 : Excludes 12 6 26 0x1735373a5a011a4aab19184668785641132301 :=
  Frontier.carry false 0x198bab45b65aab077925574668785624022301 0 0xab9a897967573a2a17 0x1735373a5a011a4aab19184668785641132301 (early validSix 0x198bab45b65aab077925574668785624022301 0x8bab45b65aab077925574668785624022301 0 (25,16,17,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s1958 : Excludes 12 6 26 0x4534373a5a011aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x4534373a5a011aab19184668785641132301 1 [(21,0x9b7b6b594b3a231908,0x91b17097b6a6a9869552756486876542203210),(23,0x9b897b6b584b3a231609,0x61b8b19196a670a79552756486876542203210)] [] [(18,0,1,false,[1]),(22,21,23,true,[6]),(25,0,1,false,[]),(27,0,1,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(86,5,7,false,[]),(87,16,4,false,[]),(89,16,18,false,[]),(91,26,27,true,[11]),(103,20,23,true,[7,9]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,0,1,true,[9]),(123,0,1,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x191b07796b6a9a685925574668785624022301 0x91b17097b6a6a9869552756486876542203210 s38 (by decide +kernel),MirrorLayer.mirror 0x168b1b19696a077a5925574668785624022301 0x61b8b19196a670a79552756486876542203210 s1956 (by decide +kernel),trivial⟩

theorem s1959 : Excludes 12 6 26 0x35373a5a011a4aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x35373a5a011a4aab19184668785641132301 1 [(23,0x0,0x1735373a5a011a4aab19184668785641132301)] [] [(18,0,1,false,[1]),(21,18,9,false,[1]),(22,21,23,true,[6]),(25,0,1,false,[]),(27,0,1,false,[]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(86,5,7,false,[5]),(87,16,16,false,[]),(89,16,18,false,[]),(91,5,7,false,[5]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,0,1,true,[9]),(123,0,1,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1957,trivial⟩

theorem s1960 : Excludes 12 6 26 0x5935373a5a4aab1519184668785641132301 :=
  early validSix 0x5935373a5a4aab1519184668785641132301 0x35373a5a4aab1519184668785641132301 0 (89,16,18,false,[]) (by decide +kernel)

theorem s1961 : Excludes 12 6 26 0x23370557455bab1519184668785641132301 :=
  early validSix 0x23370557455bab1519184668785641132301 0x370557455bab1519184668785641132301 0 (35,2,3,false,[2]) (by decide +kernel)

theorem s1962 : Excludes 12 6 26 0x2a370557455bab1519184668785641132301 :=
  early validSix 0x2a370557455bab1519184668785641132301 0x370557455bab1519184668785641132301 0 (42,2,3,false,[2]) (by decide +kernel)

theorem s1963 : Excludes 12 6 26 0x3745133a5a011aab19184668785641132301 :=
  early validSix 0x3745133a5a011aab19184668785641132301 0x45133a5a011aab19184668785641132301 0 (55,16,17,true,[7]) (by decide +kernel)

theorem s1964 : Excludes 12 6 26 0x37133a5a011a4aab19184668785641132301 :=
  early validSix 0x37133a5a011a4aab19184668785641132301 0x133a5a011a4aab19184668785641132301 0 (55,16,17,true,[7]) (by decide +kernel)

theorem s1965 : Excludes 12 6 26 0x4657796b9b077a5925574668785624022301 :=
  early validSix 0x4657796b9b077a5925574668785624022301 0x57796b9b077a5925574668785624022301 0 (70,0,25,false,[]) (by decide +kernel)

theorem s1966 : Excludes 12 6 26 0x5769796b077bab5925574668785624022301 :=
  early validSix 0x5769796b077bab5925574668785624022301 0x69796b077bab5925574668785624022301 0 (87,0,20,false,[5]) (by decide +kernel)

theorem s1967 : Excludes 12 6 26 0x46288b19898a5a5706486889672445022301 :=
  early validSix 0x46288b19898a5a5706486889672445022301 0x288b19898a5a5706486889672445022301 0 (70,0,6,false,[4]) (by decide +kernel)

theorem s1968 : Excludes 12 6 26 0xab343b3a3757141519184668785641132301 :=
  Frontier.carry false 0x394715133a7aab5719184668785641132301 0 0x9b8a786b574534 0xab343b3a3757141519184668785641132301 (early validSix 0x394715133a7aab5719184668785641132301 0x4715133a7aab5719184668785641132301 0 (57,16,4,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s1969 : Excludes 12 6 26 0xab353b3a3757141519184668785641132301 :=
  Frontier.carry false 0x13b754599b78055a57486889672445022301 0 0x9b6a594635291404 0xab353b3a3757141519184668785641132301 (early validSix 0x13b754599b78055a57486889672445022301 0xb754599b78055a57486889672445022301 0 (19,16,17,true,[3]) (by decide +kernel)) (by decide +kernel)

theorem s1970 : Excludes 12 6 26 0x144aab343a37571519184668785641132301 :=
  Frontier.carry false 0x394715133a7aab5719184668785641132301 0 0x9b8a786b574534 0x144aab343a37571519184668785641132301 (early validSix 0x394715133a7aab5719184668785641132301 0x4715133a7aab5719184668785641132301 0 (57,16,4,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s1971 : Excludes 12 6 26 0x454aab343a37571519184668785641132301 :=
  Frontier.carry false 0x674b34373a5a141519184668785641132301 0 0xab9b8a78693414 0x454aab343a37571519184668785641132301 (early validSix 0x674b34373a5a141519184668785641132301 0x4b34373a5a141519184668785641132301 0 (103,16,26,true,[7]) (by decide +kernel)) (by decide +kernel)

theorem s1972 : Excludes 12 6 26 0xab45133b3a37571519184668785641132301 :=
  Frontier.carry false 0x394715133a7aab5719184668785641132301 0 0x9b8a786b5735 0xab45133b3a37571519184668785641132301 (early validSix 0x394715133a7aab5719184668785641132301 0x4715133a7aab5719184668785641132301 0 (57,16,4,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s1973 : Excludes 12 6 26 0x6bab133b3a37571519184668785641132301 :=
  Frontier.carry false 0x463b14133bab397957184668785641132301 0 0x8978675735 0x6bab133b3a37571519184668785641132301 (early validSix 0x463b14133bab397957184668785641132301 0x3b14133bab397957184668785641132301 0 (70,21,23,true,[6]) (by decide +kernel)) (by decide +kernel)

theorem s1974 : Excludes 12 6 26 0x9bab133b3a37571519184668785641132301 :=
  Frontier.carry false 0x76a39141b1a799a57184668785641132301 0 0xab89786747342702 0x9bab133b3a37571519184668785641132301 (early validSix 0x76a39141b1a799a57184668785641132301 0x6a39141b1a799a57184668785641132301 0 (7,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s1975 : Excludes 12 6 26 0x9bab353b3a37571519184668785641132301 :=
  Frontier.carry false 0x168b1b19696a7a5925574668785624022301 0 0x9a8a79574538281505 0x9bab353b3a37571519184668785641132301 (early validSix 0x168b1b19696a7a5925574668785624022301 0x8b1b19696a7a5925574668785624022301 0 (22,0,1,false,[0,1]) (by decide +kernel)) (by decide +kernel)

theorem s1976 : Excludes 12 6 26 0x71799b343b3a5a1519184668785641132301 :=
  Frontier.carry false 0x141b066b6a9a685925574668785624022301 0 0x675945352605 0x71799b343b3a5a1519184668785641132301 (early validSix 0x141b066b6a9a685925574668785624022301 0x1b066b6a9a685925574668785624022301 0 (20,5,6,false,[1]) (by decide +kernel)) (by decide +kernel)

theorem s1977 : Excludes 12 6 26 0x5a0557453b5bab1519184668785641132301 :=
  Frontier.carry false 0x1957077b7a9a785726486889672445022301 0 0xab9b7b463b2615 0x5a0557453b5bab1519184668785641132301 (early validSix 0x1957077b7a9a785726486889672445022301 0x57077b7a9a785726486889672445022301 0 (25,16,17,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s1978 : Excludes 12 6 26 0x3417373a5a011aab19184668785641132301 :=
  Frontier.carry false 0x37133a5a011a4aab19184668785641132301 0 0x34 0x3417373a5a011aab19184668785641132301 (early validSix 0x37133a5a011a4aab19184668785641132301 0x133a5a011a4aab19184668785641132301 0 (55,16,17,true,[7]) (by decide +kernel)) (by decide +kernel)

theorem s1979 : Excludes 12 6 26 0x396901166b6a491a9a184668785641132301 :=
  Frontier.carry false 0x461b066b6a9a685925574668785624022301 0 0xab9a79463623 0x396901166b6a491a9a184668785641132301 (early validSix 0x461b066b6a9a685925574668785624022301 0x1b066b6a9a685925574668785624022301 0 (70,5,6,false,[4]) (by decide +kernel)) (by decide +kernel)

theorem s1980 : Excludes 12 6 26 0x631917133b9b59499a184668785641132301 :=
  Frontier.carry false 0x141b066b6a9a685925574668785624022301 0 0x8a684638261505 0x631917133b9b59499a184668785641132301 (early validSix 0x141b066b6a9a685925574668785624022301 0x1b066b6a9a685925574668785624022301 0 (20,5,6,false,[1]) (by decide +kernel)) (by decide +kernel)

theorem s1981 : Excludes 12 6 26 0x343aab3757141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x343aab3757141519184668785641132301 0 [(171,0x0,0xab343b3a3757141519184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(70,5,6,false,[4]),(73,16,18,false,[]),(74,16,4,false,[]),(75,4,5,false,[]),(105,16,10,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1968,trivial⟩

theorem s1982 : Excludes 12 6 26 0x9b3a5aab7a141519184668785641132301 :=
  ChargeStep.useChild 0x9b3a5aab7a141519184668785641132301 0x3a9b5aab477a141519184668785641132301 0x0 4 (by decide +kernel) (s47)

theorem s1983 : Excludes 12 6 26 0x34373a5aab141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x34373a5aab141519184668785641132301 0 [(75,0x9b3413,0x5935373a5a4aab1519184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(36,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(70,5,7,false,[]),(71,16,4,false,[]),(73,16,18,false,[]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,21,22,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1960,trivial⟩

theorem s1984 : Excludes 12 6 26 0x3a5a477aab141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5a477aab141519184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,21,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,21,23,true,[6]),(55,16,4,false,[]),(57,16,4,true,[9]),(59,26,27,true,[11]),(86,5,9,false,[5]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,16,7,false,[]),(103,5,6,false,[6]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,4,5,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s1985 : Excludes 12 6 26 0xab133b3a37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0xab133b3a37571519184668785641132301 0 [(52,0x0,0xab343b3a3757141519184668785641132301),(69,0x0,0xab45133b3a37571519184668785641132301),(74,0x34,0x144aab343a37571519184668785641132301),(107,0x0,0x6bab133b3a37571519184668785641132301),(155,0x0,0x9bab133b3a37571519184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(35,16,5,false,[2]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(54,5,6,false,[3,4]),(57,16,18,false,[]),(58,16,5,false,[]),(105,16,10,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s1968,s1972,s1970,s1973,s1974,trivial⟩

theorem s1986 : Excludes 12 6 26 0xab353b3a37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0xab353b3a37571519184668785641132301 0 [(20,0x0,0xab353b3a3757141519184668785641132301),(69,0xab9b89685b4a39231701,0x6482b89198a8a57560848698764254203210),(74,0x0,0x454aab343a37571519184668785641132301),(107,0xab9b8b78675a463b231801,0x647597b6b970a79552756486876542203210),(155,0x0,0x9bab353b3a37571519184668785641132301)] [] [(2,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(37,16,21,false,[2]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(86,5,7,false,[1,5]),(89,16,18,false,[]),(90,16,7,false,[]),(105,16,10,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s1969,MirrorLayer.mirror 0x46288b19898a5a5706486889672445022301 0x6482b89198a8a57560848698764254203210 s1967 (by decide +kernel),s1971,MirrorLayer.mirror 0x4657796b9b077a5925574668785624022301 0x647597b6b970a79552756486876542203210 s1965 (by decide +kernel),s1975,trivial⟩

theorem s1987 : Excludes 12 6 26 0x133aab4537571519184668785641132301 :=
  LayerReplay.replay validSix complete 0x133aab4537571519184668785641132301 0 [(171,0x0,0xab45133b3a37571519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(35,16,5,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(53,16,16,false,[3]),(54,5,6,false,[3]),(57,16,18,false,[]),(58,16,16,false,[]),(59,16,5,false,[]),(86,16,21,false,[]),(89,16,18,false,[]),(90,16,4,false,[]),(91,4,7,false,[5]),(105,16,10,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1972,trivial⟩

theorem s1988 : Excludes 12 6 26 0x353aab4537571519184668785641132301 :=
  LayerReplay.replay validSix complete 0x353aab4537571519184668785641132301 0 [(171,0xab9b89685b4a39231701,0x6482b89198a8a57560848698764254203210)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,21,10,false,[]),(89,16,18,false,[]),(90,16,4,false,[]),(91,4,7,false,[]),(105,16,10,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x46288b19898a5a5706486889672445022301 0x6482b89198a8a57560848698764254203210 s1967 (by decide +kernel),trivial⟩

theorem s1989 : Excludes 12 6 26 0x133a4aab37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0x133a4aab37571519184668785641132301 0 [(171,0xab9b796a564b38231901,0x759897b670b7ba9552756486876542203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(35,16,5,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(54,5,6,false,[3]),(57,16,18,false,[]),(58,16,16,false,[]),(59,4,5,false,[]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x5789796b077bab5925574668785624022301 0x759897b670b7ba9552756486876542203210 s121 (by decide +kernel),trivial⟩

theorem s1990 : Excludes 12 6 26 0x353a4aab37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0x353a4aab37571519184668785641132301 0 [(171,0xab9b89786a564b39231801,0x759697b670b7ba9552756486876542203210)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,16,21,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,7,8,false,[5]),(89,16,18,false,[]),(90,16,16,false,[]),(91,4,7,false,[]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x5769796b077bab5925574668785624022301 0x759697b670b7ba9552756486876542203210 s1966 (by decide +kernel),trivial⟩

theorem s1991 : Excludes 12 6 26 0x799b343b3a5a1519184668785641132301 :=
  ChargeStep.useChild 0x799b343b3a5a1519184668785641132301 0x71799b343b3a5a1519184668785641132301 0x0 7 (by decide +kernel) (s1976)

theorem s1992 : Excludes 12 6 26 0x455a3bab177a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x455a3bab177a1519184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,26,true,[6]),(55,16,5,false,[]),(57,16,16,true,[9]),(58,16,26,true,[10]),(86,16,11,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(90,0,1,false,[0]),(103,5,7,false,[6]),(105,16,11,true,[9]),(106,20,21,true,[9,10]),(121,16,18,false,[]),(122,16,7,false,[]),(154,5,11,false,[])]
    (by decide +kernel) trivial

theorem s1993 : Excludes 12 6 26 0x453a5aab177a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x453a5aab177a1519184668785641132301 0 [(155,0x0,0x9b453a5aab177a1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(53,16,4,false,[]),(54,21,23,true,[6]),(55,16,7,false,[]),(57,5,11,false,[]),(86,16,11,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(103,5,7,false,[6]),(105,16,11,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) ⟨s48,trivial⟩

theorem s1994 : Excludes 12 6 26 0x9b3a5aab177a1519184668785641132301 :=
  ChargeStep.useChild 0x9b3a5aab177a1519184668785641132301 0x3a9b5aab477a141519184668785641132301 0x0 4 (by decide +kernel) (s47)

theorem s1995 : Excludes 12 6 26 0x9b3a5aab477a1519184668785641132301 :=
  ChargeStep.useChild 0x9b3a5aab477a1519184668785641132301 0x3a9b5aab477a141519184668785641132301 0x0 1 (by decide +kernel) (s47)

theorem s1996 : Excludes 12 6 26 0x13373a5a4aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x13373a5a4aab1519184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,16,9,false,[2]),(37,16,16,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[3]),(54,5,7,false,[3]),(55,16,16,false,[]),(57,16,18,false,[]),(59,5,7,false,[3]),(86,4,5,false,[5]),(87,16,16,false,[]),(89,16,18,false,[]),(91,0,1,false,[0]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,21,22,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s1997 : Excludes 12 6 26 0x35373a5a4aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x35373a5a4aab1519184668785641132301 0 [] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(37,16,21,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(86,7,8,false,[5]),(87,16,16,false,[]),(89,16,18,false,[]),(91,4,7,false,[]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,21,22,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s1998 : Excludes 12 6 26 0x3a5a177a4aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5a177a4aab1519184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,21,false,[2]),(38,2,3,false,[2]),(39,16,5,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,26,27,true,[11]),(86,5,9,false,[5]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,4,7,false,[]),(103,5,6,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,4,5,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s1999 : Excludes 12 6 26 0x4534373a5aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x4534373a5aab1519184668785641132301 0 [] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(86,21,10,false,[]),(87,16,4,false,[]),(89,16,18,false,[]),(91,4,7,false,[]),(103,20,23,true,[7,9]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,21,22,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s2000 : Excludes 12 6 26 0x557453b5bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x557453b5bab1519184668785641132301 1 [(90,0x0,0x5a0557453b5bab1519184668785641132301)] [] [(35,2,3,false,[2]),(37,0,1,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,7,26,false,[]),(54,16,21,true,[6]),(55,0,1,true,[7]),(57,16,16,true,[9]),(58,16,16,false,[]),(86,21,23,true,[6]),(87,0,1,false,[]),(89,20,21,true,[9]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,21,22,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s1977,trivial⟩

theorem s2001 : Excludes 12 6 26 0x1557453b5bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x1557453b5bab1519184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,5,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,21,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,16,false,[]),(86,16,9,false,[]),(87,16,5,false,[]),(89,16,18,false,[]),(90,16,16,false,[5]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,21,22,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2002 : Excludes 12 6 26 0x370557455bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x370557455bab1519184668785641132301 1 [(53,0x3525,0x23370557455bab1519184668785641132301),(58,0x23,0x2a370557455bab1519184668785641132301),(90,0x3523,0x2a370557455bab1519184668785641132301),(155,0x9a8a7867563423,0x151b066b6a9a685925574668785624022301)] [] [(35,2,3,false,[2]),(37,0,1,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,21,23,true,[6]),(57,16,18,false,[]),(86,21,23,true,[6]),(89,20,21,true,[9]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s1961,s1962,s1962,s109,trivial⟩

theorem s2003 : Excludes 12 6 26 0x453a5a177aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x453a5a177aab1519184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,16,5,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,26,27,true,[11]),(86,5,9,false,[]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,4,7,false,[]),(103,5,6,false,[6]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,16,5,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s2004 : Excludes 12 6 26 0x14133a5a011aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x14133a5a011aab19184668785641132301 2 [] [] [(35,2,3,false,[2]),(36,0,1,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(52,0,1,false,[]),(54,16,17,true,[6]),(55,16,17,true,[7]),(57,16,16,true,[9]),(59,16,17,true,[11]),(70,0,1,false,[4]),(71,0,1,false,[4]),(73,0,1,false,[]),(75,0,1,false,[]),(103,16,21,false,[]),(105,0,10,true,[9]),(107,0,9,true,[11]),(121,16,18,false,[]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s2005 : Excludes 12 6 26 0x45133a5a011aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x45133a5a011aab19184668785641132301 1 [] [] [(18,0,1,false,[1]),(21,0,1,false,[1]),(22,0,1,false,[1]),(23,0,1,false,[1]),(25,0,1,false,[]),(27,0,1,false,[]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,16,17,true,[6]),(55,16,17,true,[7]),(57,16,16,true,[9]),(59,16,17,true,[11]),(86,16,5,false,[]),(87,16,4,false,[5]),(89,16,18,false,[]),(91,4,5,false,[5]),(103,16,21,false,[]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s2006 : Excludes 12 6 26 0x34373a5a011aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x34373a5a011aab19184668785641132301 1 [(23,0x0,0x3417373a5a011aab19184668785641132301),(69,0x0,0x4534373a5a011aab19184668785641132301)] [] [(18,0,1,false,[1]),(20,0,1,false,[1]),(22,21,23,true,[6]),(25,0,1,false,[]),(27,0,1,false,[]),(36,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(70,16,21,false,[]),(71,0,1,false,[]),(73,16,18,false,[]),(75,4,7,false,[4]),(103,20,23,true,[7,9]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,0,1,true,[9]),(123,0,1,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1978,s1958,trivial⟩

theorem s2007 : Excludes 12 6 26 0x45373a5a011aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x45373a5a011aab19184668785641132301 1 [(23,0x0,0x3745133a5a011aab19184668785641132301),(53,0x0,0x4534373a5a011aab19184668785641132301)] [] [(18,0,1,false,[1]),(21,4,5,false,[1]),(22,21,23,true,[6]),(25,0,1,false,[]),(27,0,1,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(86,16,5,false,[]),(87,16,4,false,[]),(89,16,18,false,[]),(91,4,5,false,[5]),(103,20,23,true,[7,9]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,0,1,true,[9]),(123,0,1,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1963,s1958,trivial⟩

theorem s2008 : Excludes 12 6 26 0x34373a5a141aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x34373a5a141aab19184668785641132301 0 [] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(36,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(70,4,7,false,[4]),(71,16,4,false,[]),(73,16,18,false,[]),(75,4,7,false,[]),(103,20,23,true,[7,9]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s2009 : Excludes 12 6 26 0x4513373a5a1aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x4513373a5a1aab19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,16,21,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[3]),(54,16,7,false,[3]),(55,16,16,false,[]),(57,16,18,false,[]),(59,16,7,false,[]),(86,16,5,false,[]),(87,16,4,false,[]),(89,16,18,false,[]),(91,4,5,false,[5]),(103,20,23,true,[7,9]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s2010 : Excludes 12 6 26 0x4534373a5a1aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x4534373a5a1aab19184668785641132301 0 [(1,0x0,0x4534373a5a011aab19184668785641132301),(18,0x1202,0x4534373a5a011aab19184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(86,5,7,false,[]),(87,16,4,false,[]),(89,16,18,false,[]),(91,26,27,true,[11]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1958,s1958,trivial⟩

theorem s2011 : Excludes 12 6 26 0x133a5a011a4aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x133a5a011a4aab19184668785641132301 1 [] [] [(18,0,1,false,[1]),(22,0,1,false,[1]),(23,0,1,false,[1]),(25,0,1,false,[]),(27,0,1,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,16,17,true,[6]),(55,16,17,true,[7]),(57,16,16,true,[9]),(59,16,17,true,[11]),(103,16,21,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s2012 : Excludes 12 6 26 0x373a5a011a4aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x373a5a011a4aab19184668785641132301 1 [(23,0x0,0x37133a5a011a4aab19184668785641132301),(53,0x0,0x35373a5a011a4aab19184668785641132301)] [] [(18,0,1,false,[1]),(22,21,23,true,[6]),(25,0,1,false,[]),(27,0,1,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,0,1,true,[9]),(123,0,1,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1964,s1959,trivial⟩

theorem s2013 : Excludes 12 6 26 0x13373a5a1a4aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x13373a5a1a4aab19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,16,21,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,4,7,false,[3]),(55,16,16,false,[]),(57,16,18,false,[]),(59,4,7,false,[]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s2014 : Excludes 12 6 26 0x35373a5a1a4aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x35373a5a1a4aab19184668785641132301 0 [(1,0x0,0x35373a5a011a4aab19184668785641132301),(18,0x1202,0x35373a5a011a4aab19184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(37,16,9,false,[1,2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(86,5,7,false,[5]),(87,16,16,false,[]),(89,16,18,false,[]),(91,5,7,false,[5]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1959,s1959,trivial⟩

theorem s2015 : Excludes 12 6 26 0x17133a7a5a4aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x17133a7a5a4aab19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,20,21,true,[6,9]),(55,16,16,false,[]),(57,16,4,true,[9]),(59,21,22,true,[11]),(103,21,9,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,7,9,false,[7]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s2016 : Excludes 12 6 26 0x15133a7a455aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x15133a7a455aab19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,20,21,true,[6,9]),(57,16,4,true,[9]),(59,21,22,true,[11]),(86,5,9,false,[]),(89,16,18,false,[]),(91,4,9,false,[]),(105,16,10,true,[9]),(107,21,23,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s2017 : Excludes 12 6 26 0x4714133a7a5aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x4714133a7a5aab19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,20,21,true,[6,9]),(55,16,4,false,[]),(57,16,4,true,[9]),(59,21,22,true,[11]),(103,21,9,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s2018 : Excludes 12 6 26 0x4715133a7a5aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x4715133a7a5aab19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,9,false,[2]),(38,2,3,false,[2]),(39,16,4,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,20,21,true,[6,9]),(55,16,4,false,[]),(57,16,4,true,[9]),(59,21,22,true,[11]),(86,5,7,false,[5]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,16,9,false,[]),(103,16,21,false,[]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,4,5,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) trivial

theorem s2019 : Excludes 12 6 26 0x5566b6a19491a9a184668785641132301 :=
  LayerReplay.replay validSix complete 0x5566b6a19491a9a184668785641132301 1 [(59,0x7967563423,0x151b066b6a9a685925574668785624022301)] [] [(18,2,3,false,[1]),(21,0,1,false,[1]),(22,4,5,false,[1]),(23,4,21,false,[1]),(27,4,9,false,[1]),(37,0,1,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(86,0,1,false,[]),(87,7,11,false,[5]),(89,25,26,true,[9]),(91,0,1,false,[]),(103,5,11,false,[6]),(105,5,11,false,[6]),(107,4,5,false,[]),(121,7,11,false,[7]),(123,20,21,false,[]),(155,21,23,false,[])]
    (by decide +kernel) ⟨s109,trivial⟩

theorem s2020 : Excludes 12 6 26 0x15566b6a19491a9a184668785641132301 :=
  LayerReplay.replay validSix complete 0x15566b6a19491a9a184668785641132301 0 [(59,0x8a7a,0x9b371557455bab1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(86,4,5,false,[5]),(87,7,11,false,[5]),(89,4,5,false,[]),(91,4,9,false,[]),(103,5,11,false,[6]),(105,5,11,false,[6]),(107,4,5,false,[]),(121,7,11,false,[7]),(123,20,21,false,[]),(155,21,23,false,[])]
    (by decide +kernel) ⟨s49,trivial⟩

theorem s2021 : Excludes 12 6 26 0x3b01166b6a491a9a184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b01166b6a491a9a184668785641132301 1 [(19,0x453523,0x151b066b6a9a685925574668785624022301),(25,0x7967563423,0x151b066b6a9a685925574668785624022301),(57,0x7967562413,0x151b066b6a9a685925574668785624022301),(105,0x7957362413,0x151b066b6a9a685925574668785624022301)] [] [(18,0,1,false,[1]),(21,5,11,false,[1]),(22,0,1,false,[]),(23,7,11,false,[1]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(53,5,11,false,[3]),(54,20,21,true,[6]),(55,7,11,false,[3]),(86,5,11,false,[5]),(87,5,11,false,[5]),(89,5,11,false,[5]),(103,7,11,false,[6]),(121,7,11,false,[7])]
    (by decide +kernel) ⟨s109,s109,s109,s109,trivial⟩

theorem s2022 : Excludes 12 6 26 0x6901166b6a491a9a184668785641132301 :=
  LayerReplay.replay validSix complete 0x6901166b6a491a9a184668785641132301 1 [(57,0x0,0x396901166b6a491a9a184668785641132301),(59,0x7957362413,0x151b066b6a9a685925574668785624022301)] [] [(18,0,1,false,[1]),(21,5,11,false,[1]),(22,4,9,false,[1]),(23,7,11,false,[1]),(25,0,1,false,[]),(27,0,1,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(86,4,9,false,[5]),(87,5,11,false,[5]),(89,5,11,false,[5]),(91,20,23,false,[]),(103,4,9,false,[6]),(107,4,9,false,[6]),(121,7,11,false,[7]),(123,20,21,false,[]),(155,21,23,false,[])]
    (by decide +kernel) ⟨s1979,s109,trivial⟩

theorem s2023 : Excludes 12 6 26 0x1917133b9b59499a184668785641132301 :=
  ChargeStep.useChild 0x1917133b9b59499a184668785641132301 0x631917133b9b59499a184668785641132301 0x0 19 (by decide +kernel) (s1980)

theorem s2024 : Excludes 12 6 26 0x1917133b9b45599a184668785641132301 :=
  ChargeStep.useChild 0x1917133b9b45599a184668785641132301 0x50a3a7b5547541a191816486876514313210 0xab9b7969564a36291806 19 (by decide +kernel) (MirrorLayer.mirror 0x53a7a5b4557141a19184668785641132301 0x50a3a7b5547541a191816486876514313210 s50 (by decide +kernel))

theorem s2025 : Excludes 12 6 26 0x191749133b9b599a184668785641132301 :=
  ChargeStep.useChild 0x191749133b9b599a184668785641132301 0x141b066b6a9a685925574668785624022301 0x8a684638261505 19 (by decide +kernel) (s111)

theorem s2026 : Excludes 12 6 26 0x379b3b3a5a141519184668785641132301 :=
  early validSix 0x379b3b3a5a141519184668785641132301 0x9b3b3a5a141519184668785641132301 0 (55,20,21,false,[3]) (by decide +kernel)

theorem s2027 : Excludes 12 6 26 0xaab343a37571519184668785641132301 :=
  early validSix 0xaab343a37571519184668785641132301 0xab343a37571519184668785641132301 0 (10,0,1,false,[0]) (by decide +kernel)

theorem s2028 : Excludes 12 6 26 0x459b343b3a5a1519184668785641132301 :=
  early validSix 0x459b343b3a5a1519184668785641132301 0x9b343b3a5a1519184668785641132301 0 (69,5,9,false,[1,4]) (by decide +kernel)

theorem s2029 : Excludes 12 6 26 0x235057453a5a1519184668785641132301 :=
  early validSix 0x235057453a5a1519184668785641132301 0x5057453a5a1519184668785641132301 0 (35,2,3,false,[2]) (by decide +kernel)

theorem s2030 : Excludes 12 6 26 0x159b011aab455a19184668785641132301 :=
  early validSix 0x159b011aab455a19184668785641132301 0x9b011aab455a19184668785641132301 0 (21,4,5,false,[1]) (by decide +kernel)

theorem s2031 : Excludes 12 6 26 0x7a011a4a3bab5a19184668785641132301 :=
  early validSix 0x7a011a4a3bab5a19184668785641132301 0x11a4a3bab5a19184668785641132301 0 (122,26,27,true,[10]) (by decide +kernel)

theorem s2032 : Excludes 12 6 26 0x37133a5a011aab19184668785641132301 :=
  early validSix 0x37133a5a011aab19184668785641132301 0x133a5a011aab19184668785641132301 0 (55,16,17,true,[7]) (by decide +kernel)

theorem s2033 : Excludes 12 6 26 0x173a9a577a4aab59184668785641132301 :=
  early validSix 0x173a9a577a4aab59184668785641132301 0x3a9a577a4aab59184668785641132301 0 (23,16,18,false,[]) (by decide +kernel)

theorem s2034 : Excludes 12 6 26 0x696a01191b491a9a184668785641132301 :=
  early validSix 0x696a01191b491a9a184668785641132301 0x6a01191b491a9a184668785641132301 0 (105,21,23,false,[]) (by decide +kernel)

theorem s2035 : Excludes 12 6 26 0x9b1779153a491a9a184668785641132301 :=
  early validSix 0x9b1779153a491a9a184668785641132301 0x1779153a491a9a184668785641132301 0 (155,25,26,true,[11]) (by decide +kernel)

theorem s2036 : Excludes 12 6 26 0x2b3901171959499a184668785641132301 :=
  early validSix 0x2b3901171959499a184668785641132301 0x3901171959499a184668785641132301 0 (43,2,3,false,[2]) (by decide +kernel)

theorem s2037 : Excludes 12 6 26 0x16b3b391959499a184668785641132301 :=
  early validSix 0x16b3b391959499a184668785641132301 0x6b3b391959499a184668785641132301 0 (1,0,1,false,[0]) (by decide +kernel)

theorem s2038 : Excludes 12 6 26 0x133a133b9b59499a184668785641132301 :=
  early validSix 0x133a133b9b59499a184668785641132301 0x3a133b9b59499a184668785641132301 0 (19,25,26,false,[]) (by decide +kernel)

theorem s2039 : Excludes 12 6 26 0x1535373b9b59499a184668785641132301 :=
  early validSix 0x1535373b9b59499a184668785641132301 0x35373b9b59499a184668785641132301 0 (21,16,18,false,[]) (by decide +kernel)

theorem s2040 : Excludes 12 6 26 0x673a133b9b45599a184668785641132301 :=
  early validSix 0x673a133b9b45599a184668785641132301 0x3a133b9b45599a184668785641132301 0 (103,16,21,false,[]) (by decide +kernel)

theorem s2041 : Excludes 12 6 26 0x121b6b6a9a684a04494668785624022301 :=
  early validSix 0x121b6b6a9a684a04494668785624022301 0x1b6b6a9a684a04494668785624022301 0 (18,0,2,false,[1]) (by decide +kernel)

theorem s2042 : Excludes 12 6 26 0x188b9b6a24499a04494668785624022301 :=
  early validSix 0x188b9b6a24499a04494668785624022301 0x8b9b6a24499a04494668785624022301 0 (24,16,17,true,[8]) (by decide +kernel)

theorem s2043 : Excludes 12 6 26 0x141b9b24b64aab04494668785624022301 :=
  early validSix 0x141b9b24b64aab04494668785624022301 0x1b9b24b64aab04494668785624022301 0 (20,0,2,false,[1]) (by decide +kernel)

theorem s2044 : Excludes 12 6 26 0x9a577b077a685925574668785624022301 :=
  early validSix 0x9a577b077a685925574668785624022301 0x577b077a685925574668785624022301 0 (154,21,22,true,[10]) (by decide +kernel)

theorem s2045 : Excludes 12 6 26 0x5619696a077a5925574668785624022301 :=
  early validSix 0x5619696a077a5925574668785624022301 0x19696a077a5925574668785624022301 0 (86,0,2,false,[]) (by decide +kernel)

theorem s2046 : Excludes 12 6 26 0x9a575aab07796825574668785624022301 :=
  early validSix 0x9a575aab07796825574668785624022301 0x575aab07796825574668785624022301 0 (154,21,22,true,[10]) (by decide +kernel)

theorem s2047 : Excludes 12 6 26 0x58055b45a6599a25574668785624022301 :=
  early validSix 0x58055b45a6599a25574668785624022301 0x55b45a6599a25574668785624022301 0 (88,0,2,false,[]) (by decide +kernel)

theorem s2048 : Excludes 12 6 26 0x17785667277a6bab594668785624022301 :=
  early validSix 0x17785667277a6bab594668785624022301 0x785667277a6bab594668785624022301 0 (23,16,17,true,[7]) (by decide +kernel)

theorem s2049 : Excludes 12 6 26 0x591bab099b24499a684668785624022301 :=
  early validSix 0x591bab099b24499a684668785624022301 0x1bab099b24499a684668785624022301 0 (89,5,6,false,[5]) (by decide +kernel)

theorem s2050 : Excludes 12 6 26 0x135759099b25599a684668785624022301 :=
  early validSix 0x135759099b25599a684668785624022301 0x5759099b25599a684668785624022301 0 (19,16,17,true,[3]) (by decide +kernel)

theorem s2051 : Excludes 12 6 26 0x5b9a98277b795a06486889672445022301 :=
  early validSix 0x5b9a98277b795a06486889672445022301 0x9a98277b795a06486889672445022301 0 (91,22,24,true,[11]) (by decide +kernel)

theorem s2052 : Excludes 12 6 26 0x9ba8565b055a5726486889672445022301 :=
  early validSix 0x9ba8565b055a5726486889672445022301 0xa8565b055a5726486889672445022301 0 (155,4,6,true,[11]) (by decide +kernel)

theorem s2053 : Excludes 12 6 26 0xab3b3a3757141519184668785641132301 :=
  Frontier.carry false 0x3947133a7aab5719184668785641132301 0 0x9b8a786b57453414 0xab3b3a3757141519184668785641132301 (early validSix 0x3947133a7aab5719184668785641132301 0x47133a7aab5719184668785641132301 0 (57,16,4,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s2054 : Excludes 12 6 26 0x353aab3757141519184668785641132301 :=
  Frontier.carry false 0x568b45566b6a9a25574668785624022301 0 0x9a8b7a694734291207 0x353aab3757141519184668785641132301 (early validSix 0x568b45566b6a9a25574668785624022301 0x8b45566b6a9a25574668785624022301 0 (86,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2055 : Excludes 12 6 26 0x3b7b5a477a141519184668785641132301 :=
  Frontier.carry false 0x62b910a1ba54a591816486876514313210 0 0x8978564b382a1809 0x3b7b5a477a141519184668785641132301 (MirrorLayer.mirror 0x269b011aab455a19184668785641132301 0x62b910a1ba54a591816486876514313210 (early validSix 0x269b011aab455a19184668785641132301 0x9b011aab455a19184668785641132301 0 (38,2,3,false,[2]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s2056 : Excludes 12 6 26 0x353b7b477a141519184668785641132301 :=
  Frontier.carry false 0x61b910a1ba54a591816486876514313210 0 0x897868584b362a1809 0x353b7b477a141519184668785641132301 (MirrorLayer.mirror 0x169b011aab455a19184668785641132301 0x61b910a1ba54a591816486876514313210 (early validSix 0x169b011aab455a19184668785641132301 0x9b011aab455a19184668785641132301 0 (22,21,23,true,[6]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s2057 : Excludes 12 6 26 0x3a3b7b477a141519184668785641132301 :=
  Frontier.carry false 0x21b910a1ba54a591816486876514313210 0 0x9a897a67564b3a2a1809 0x3a3b7b477a141519184668785641132301 (MirrorLayer.mirror 0x129b011aab455a19184668785641132301 0x21b910a1ba54a591816486876514313210 (early validSix 0x129b011aab455a19184668785641132301 0x9b011aab455a19184668785641132301 0 (18,0,1,false,[1]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s2058 : Excludes 12 6 26 0x5a3bab477a141519184668785641132301 :=
  Frontier.carry false 0x6a15173b4a1bab59184668785641132301 0 0x6756 0x5a3bab477a141519184668785641132301 (early validSix 0x6a15173b4a1bab59184668785641132301 0x15173b4a1bab59184668785641132301 0 (106,21,23,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s2059 : Excludes 12 6 26 0x473a5aab7a141519184668785641132301 :=
  Frontier.carry false 0xb490b9a6a9869552756486876542203210 0 0xab9b675b4a39231801 0x473a5aab7a141519184668785641132301 (MirrorLayer.mirror 0x4b099b6a9a685925574668785624022301 0xb490b9a6a9869552756486876542203210 (early validSix 0x4b099b6a9a685925574668785624022301 0x99b6a9a685925574668785624022301 0 (75,5,6,false,[4]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s2060 : Excludes 12 6 26 0x35373a5aab141519184668785641132301 :=
  Frontier.carry false 0x568b45566b6a9a25574668785624022301 0 0xab8a79694734291207 0x35373a5aab141519184668785641132301 (early validSix 0x568b45566b6a9a25574668785624022301 0x8b45566b6a9a25574668785624022301 0 (86,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2061 : Excludes 12 6 26 0x477a3b5bab141519184668785641132301 :=
  Frontier.carry false 0x19493b9b577aab59184668785641132301 0 0x574514 0x477a3b5bab141519184668785641132301 (early validSix 0x19493b9b577aab59184668785641132301 0x493b9b577aab59184668785641132301 0 (25,25,26,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s2062 : Excludes 12 6 26 0x9b477a5bab141519184668785641132301 :=
  Frontier.carry false 0x6a3bab599b9a4557384668785641132301 0 0x9a796a56453a291406 0x9b477a5bab141519184668785641132301 (early validSix 0x6a3bab599b9a4557384668785641132301 0x3bab599b9a4557384668785641132301 0 (106,21,23,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s2063 : Excludes 12 6 26 0xab4b343a37571519184668785641132301 :=
  Frontier.carry false 0x3947133a7aab5719184668785641132301 0 0x9b8a786b57453415 0xab4b343a37571519184668785641132301 (early validSix 0x3947133a7aab5719184668785641132301 0x47133a7aab5719184668785641132301 0 (57,16,4,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s2064 : Excludes 12 6 26 0x9bab343a37571519184668785641132301 :=
  Frontier.carry false 0x63a133b9b59499a184668785641132301 0 0x8a78694934271202 0x9bab343a37571519184668785641132301 (early validSix 0x63a133b9b59499a184668785641132301 0x3a133b9b59499a184668785641132301 0 (6,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2065 : Excludes 12 6 26 0xab343b3a37571519184668785641132301 :=
  Frontier.carry false 0x3947133a7aab5719184668785641132301 0 0x9b8a786b57453415 0xab343b3a37571519184668785641132301 (early validSix 0x3947133a7aab5719184668785641132301 0x47133a7aab5719184668785641132301 0 (57,16,4,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s2066 : Excludes 12 6 26 0xab453b3a37571519184668785641132301 :=
  Frontier.carry false 0x3947133a7aab5719184668785641132301 0 0x9b8a786b573515 0xab453b3a37571519184668785641132301 (early validSix 0x3947133a7aab5719184668785641132301 0x47133a7aab5719184668785641132301 0 (57,16,4,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s2067 : Excludes 12 6 26 0x6bab3b3a37571519184668785641132301 :=
  Frontier.carry false 0x151906696bab499a684668785624022301 0 0x9a8978675a47342a07 0x6bab3b3a37571519184668785641132301 (early validSix 0x151906696bab499a684668785624022301 0x1906696bab499a684668785624022301 0 (21,5,6,false,[1,4]) (by decide +kernel)) (by decide +kernel)

theorem s2068 : Excludes 12 6 26 0x9bab3b3a37571519184668785641132301 :=
  Frontier.carry false 0x76a391b1a799a57184668785641132301 0 0xab8978674734271402 0x9bab3b3a37571519184668785641132301 (early validSix 0x76a391b1a799a57184668785641132301 0x6a391b1a799a57184668785641132301 0 (7,0,1,false,[0,4]) (by decide +kernel)) (by decide +kernel)

theorem s2069 : Excludes 12 6 26 0x5a4a3bab177a1519184668785641132301 :=
  Frontier.carry false 0x6a15173b4a1bab59184668785641132301 0 0x6756 0x5a4a3bab177a1519184668785641132301 (early validSix 0x6a15173b4a1bab59184668785641132301 0x15173b4a1bab59184668785641132301 0 (106,21,23,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s2070 : Excludes 12 6 26 0x9b453a5aab7a1519184668785641132301 :=
  Frontier.carry false 0x39b3b3a7a455719184668785641132301 0 0x271202 0x9b453a5aab7a1519184668785641132301 (early validSix 0x39b3b3a7a455719184668785641132301 0x9b3b3a7a455719184668785641132301 0 (3,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2071 : Excludes 12 6 26 0x177a3b5b4aab1519184668785641132301 :=
  Frontier.carry false 0x19577a3b9b4aab59184668785641132301 0 0x574514 0x177a3b5b4aab1519184668785641132301 (early validSix 0x19577a3b9b4aab59184668785641132301 0x577a3b9b4aab59184668785641132301 0 (25,25,26,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s2072 : Excludes 12 6 26 0x4513373a5aab1519184668785641132301 :=
  Frontier.carry false 0x568b45566b6a9a25574668785624022301 0 0xab8a79695735291207 0x4513373a5aab1519184668785641132301 (early validSix 0x568b45566b6a9a25574668785624022301 0x8b45566b6a9a25574668785624022301 0 (86,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2073 : Excludes 12 6 26 0x177a453b5bab1519184668785641132301 :=
  Frontier.carry false 0x19577a3b9bab4559184668785641132301 0 0x574514 0x177a453b5bab1519184668785641132301 (early validSix 0x19577a3b9bab4559184668785641132301 0x577a3b9bab4559184668785641132301 0 (25,25,26,true,[9]) (by decide +kernel)) (by decide +kernel)

theorem s2074 : Excludes 12 6 26 0x5a0557455bab1519184668785641132301 :=
  Frontier.carry false 0x9a0117477bab5719184668785641132301 0 0x9a6919 0x5a0557455bab1519184668785641132301 (early validSix 0x9a0117477bab5719184668785641132301 0x117477bab5719184668785641132301 0 (154,20,21,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s2075 : Excludes 12 6 26 0x9b0557455bab1519184668785641132301 :=
  Frontier.carry false 0x1705566b6a491a9a184668785641132301 0 0xab9b7b69 0x9b0557455bab1519184668785641132301 (early validSix 0x1705566b6a491a9a184668785641132301 0x5566b6a491a9a184668785641132301 0 (23,7,11,false,[1]) (by decide +kernel)) (by decide +kernel)

theorem s2076 : Excludes 12 6 26 0x1517011aab455a19184668785641132301 :=
  Frontier.carry false 0x13757aab07796825574668785624022301 0 0x7a6b47362412 0x1517011aab455a19184668785641132301 (early validSix 0x13757aab07796825574668785624022301 0x757aab07796825574668785624022301 0 (19,16,17,true,[3]) (by decide +kernel)) (by decide +kernel)

theorem s2077 : Excludes 12 6 26 0x3b17011aab455a19184668785641132301 :=
  Frontier.carry false 0x27011a4a3bab5a19184668785641132301 0 0x6a12 0x3b17011aab455a19184668785641132301 (early validSix 0x27011a4a3bab5a19184668785641132301 0x11a4a3bab5a19184668785641132301 0 (39,2,3,false,[2]) (by decide +kernel)) (by decide +kernel)

theorem s2078 : Excludes 12 6 26 0x3b1417011aab5a19184668785641132301 :=
  Frontier.carry false 0x7197879550a57562848698764254203210 0 0xab796747352a1908 0x3b1417011aab5a19184668785641132301 (MirrorLayer.mirror 0x17797859055a5726486889672445022301 0x7197879550a57562848698764254203210 (early validSix 0x17797859055a5726486889672445022301 0x797859055a5726486889672445022301 0 (23,16,17,true,[7]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s2079 : Excludes 12 6 26 0x9b1417011aab5a19184668785641132301 :=
  Frontier.carry false 0x5a244619696bab04494668785624022301 0 0x897a6745382712 0x9b1417011aab5a19184668785641132301 (early validSix 0x5a244619696bab04494668785624022301 0x244619696bab04494668785624022301 0 (90,5,6,false,[5]) (by decide +kernel)) (by decide +kernel)

theorem s2080 : Excludes 12 6 26 0x3b1517011aab5a19184668785641132301 :=
  Frontier.carry false 0xa15173b4a1bab59184668785641132301 0 0x6a391401 0x3b1517011aab5a19184668785641132301 (early validSix 0xa15173b4a1bab59184668785641132301 0x15173b4a1bab59184668785641132301 0 (10,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2081 : Excludes 12 6 26 0x17011a4a3bab5a19184668785641132301 :=
  Frontier.carry false 0x434373a5a141519184668785641132301 0 0xab47372501 0x17011a4a3bab5a19184668785641132301 (early validSix 0x434373a5a141519184668785641132301 0x34373a5a141519184668785641132301 0 (4,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2082 : Excludes 12 6 26 0x473a7a15011aab19184668785641132301 :=
  Frontier.carry false 0x53b7b477a141519184668785641132301 0 0xab01 0x473a7a15011aab19184668785641132301 (early validSix 0x53b7b477a141519184668785641132301 0x3b7b477a141519184668785641132301 0 (5,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2083 : Excludes 12 6 26 0x35373a5a011aab19184668785641132301 :=
  Frontier.carry false 0x568b45566b6a9a25574668785624022301 0 0xab8a674934291702 0x35373a5a011aab19184668785641132301 (early validSix 0x568b45566b6a9a25574668785624022301 0x8b45566b6a9a25574668785624022301 0 (86,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2084 : Excludes 12 6 26 0x35373a5a141aab19184668785641132301 :=
  Frontier.carry false 0x568b45566b6a9a25574668785624022301 0 0xab8a79694734291207 0x35373a5a141aab19184668785641132301 (early validSix 0x568b45566b6a9a25574668785624022301 0x8b45566b6a9a25574668785624022301 0 (86,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2085 : Excludes 12 6 26 0x3a7a15011a4aab19184668785641132301 :=
  Frontier.carry false 0x53b7b477a141519184668785641132301 0 0xab01 0x3a7a15011a4aab19184668785641132301 (early validSix 0x53b7b477a141519184668785641132301 0x3b7b477a141519184668785641132301 0 (5,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2086 : Excludes 12 6 26 0x17133a7a455aab19184668785641132301 :=
  Frontier.carry false 0x568b45566b6a9a25574668785624022301 0 0xab8a695736291207 0x17133a7a455aab19184668785641132301 (early validSix 0x568b45566b6a9a25574668785624022301 0x8b45566b6a9a25574668785624022301 0 (86,5,6,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2087 : Excludes 12 6 26 0x7a15173b4a1bab59184668785641132301 :=
  Frontier.carry false 0x191b9b45b64aab04494668785624022301 0 0x9a8a6a5738271505 0x7a15173b4a1bab59184668785641132301 (early validSix 0x191b9b45b64aab04494668785624022301 0x1b9b45b64aab04494668785624022301 0 (25,16,17,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2088 : Excludes 12 6 26 0x7b3901171959499a184668785641132301 :=
  Frontier.carry false 0x675057453a5a1519184668785641132301 0 0x9a7b6b451404 0x7b3901171959499a184668785641132301 (early validSix 0x675057453a5a1519184668785641132301 0x5057453a5a1519184668785641132301 0 (103,21,23,true,[7]) (by decide +kernel)) (by decide +kernel)

theorem s2089 : Excludes 12 6 26 0x17133b391959499a184668785641132301 :=
  Frontier.carry false 0x75b910a1ba54a591816486876514313210 0 0xab9b79685a4b3a271806 0x17133b391959499a184668785641132301 (MirrorLayer.mirror 0x579b011aab455a19184668785641132301 0x75b910a1ba54a591816486876514313210 (early validSix 0x579b011aab455a19184668785641132301 0x9b011aab455a19184668785641132301 0 (87,4,5,false,[5]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s2090 : Excludes 12 6 26 0x1736133b9b59499a184668785641132301 :=
  Frontier.carry false 0x39b3b3a7a455719184668785641132301 0 0x8a796839271202 0x1736133b9b59499a184668785641132301 (early validSix 0x39b3b3a7a455719184668785641132301 0x9b3b3a7a455719184668785641132301 0 (3,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2091 : Excludes 12 6 26 0x373a133b9b59499a184668785641132301 :=
  Frontier.carry false 0x66a47391a799a57184668785641132301 0 0xab9b7b6b3b271b01 0x373a133b9b59499a184668785641132301 (early validSix 0x66a47391a799a57184668785641132301 0x6a47391a799a57184668785641132301 0 (6,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2092 : Excludes 12 6 26 0x1736133b9b45599a184668785641132301 :=
  Frontier.carry false 0x236133b9b45599a184668785641132301 0 0x2701 0x1736133b9b45599a184668785641132301 (early validSix 0x236133b9b45599a184668785641132301 0x36133b9b45599a184668785641132301 0 (2,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2093 : Excludes 12 6 26 0x373a133b9b45599a184668785641132301 :=
  Frontier.carry false 0x63a133b9b59499a184668785641132301 0 0x67372702 0x373a133b9b45599a184668785641132301 (early validSix 0x63a133b9b59499a184668785641132301 0x3a133b9b59499a184668785641132301 0 (6,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2094 : Excludes 12 6 26 0x171949133b9b599a184668785641132301 :=
  Frontier.carry false 0x75b910a1ba54a591816486876514313210 0 0x9a79684b35271806 0x171949133b9b599a184668785641132301 (MirrorLayer.mirror 0x579b011aab455a19184668785641132301 0x75b910a1ba54a591816486876514313210 (early validSix 0x579b011aab455a19184668785641132301 0x9b011aab455a19184668785641132301 0 (87,4,5,false,[5]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s2095 : Excludes 12 6 26 0x171b9b577aab4559384668785641132301 :=
  Frontier.carry false 0x173b9b577a4aab59384668785641132301 0 0x0 0x171b9b577aab4559384668785641132301 (early validSix 0x173b9b577a4aab59384668785641132301 0x3b9b577a4aab59384668785641132301 0 (23,5,7,false,[1]) (by decide +kernel)) (by decide +kernel)

theorem s2096 : Excludes 12 6 26 0x3aab3757141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3aab3757141519184668785641132301 0 [(52,0x0,0x343aab3757141519184668785641132301),(53,0x0,0x353aab3757141519184668785641132301),(171,0x0,0xab3b3a3757141519184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(70,16,5,false,[]),(74,16,4,false,[]),(75,4,5,false,[4]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1981,s2054,s2053,trivial⟩

theorem s2097 : Excludes 12 6 26 0x477b3a5a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x477b3a5a141519184668785641132301 0 [(59,0xab8a69594735271505,0x188b9b6a24499a04494668785624022301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,21,23,true,[6]),(55,4,7,false,[]),(57,20,21,true,[9]),(86,5,9,false,[5]),(87,16,5,false,[5]),(89,16,18,false,[]),(91,5,9,false,[5]),(103,5,7,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,4,5,false,[]),(155,4,5,true,[11])]
    (by decide +kernel) ⟨s2042,trivial⟩

theorem s2098 : Excludes 12 6 26 0x3a5a477a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5a477a141519184668785641132301 0 [(123,0x9b79594514,0x173a9a577a4aab59184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,16,26,true,[6]),(55,16,4,false,[]),(57,16,4,true,[9]),(59,16,26,true,[11]),(86,5,9,false,[5]),(87,5,7,false,[5]),(89,16,18,false,[]),(91,5,9,false,[5]),(103,5,7,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s2033,trivial⟩

theorem s2099 : Excludes 12 6 26 0x3b7b477a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b477a141519184668785641132301 0 [(53,0x0,0x353b7b477a141519184668785641132301),(58,0x0,0x3a3b7b477a141519184668785641132301),(90,0x0,0x3b7b5a477a141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,4,5,true,[9]),(86,23,9,false,[]),(87,16,5,false,[5]),(89,16,18,false,[]),(103,4,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,16,7,false,[7]),(154,4,5,true,[10])]
    (by decide +kernel) ⟨s2056,s2057,s2055,trivial⟩

theorem s2100 : Excludes 12 6 26 0x3bab477a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab477a141519184668785641132301 0 [(90,0x0,0x5a3bab477a141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,26,true,[5]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,16,false,[]),(86,23,9,false,[]),(87,4,7,false,[]),(89,16,18,false,[]),(103,5,7,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,16,7,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2058,trivial⟩

theorem s2101 : Excludes 12 6 26 0x9bab477a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x9bab477a141519184668785641132301 0 [(90,0x675a4b38231801,0xa5b6b95495a98652756486876542203210)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,23,9,false,[]),(87,4,7,false,[]),(89,5,26,false,[]),(103,5,7,false,[]),(105,20,23,true,[9]),(106,21,23,true,[10]),(121,25,26,true,[9]),(122,4,7,false,[7]),(154,20,21,false,[])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x5a6b9b45599a6825574668785624022301 0xa5b6b95495a98652756486876542203210 s264 (by decide +kernel),trivial⟩

theorem s2102 : Excludes 12 6 26 0x5a3bab7a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5a3bab7a141519184668785641132301 0 [(71,0x0,0x5a3bab477a141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(52,4,5,false,[3]),(54,16,26,true,[6]),(57,16,16,true,[9]),(58,16,26,true,[10]),(70,16,5,false,[]),(74,0,1,false,[0]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(154,5,11,false,[5])]
    (by decide +kernel) ⟨s2058,trivial⟩

theorem s2103 : Excludes 12 6 26 0x3a5aab7a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5aab7a141519184668785641132301 0 [(71,0x0,0x473a5aab7a141519184668785641132301),(155,0x0,0x9b3a5aab7a141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(52,16,4,false,[]),(54,21,23,true,[6]),(57,5,11,false,[5]),(70,16,5,false,[]),(105,20,21,true,[9])]
    (by decide +kernel) ⟨s2059,s1982,trivial⟩

theorem s2104 : Excludes 12 6 26 0x9b5aab7a141519184668785641132301 :=
  ChargeStep.useChild 0x9b5aab7a141519184668785641132301 0xa5b6b95495a98652756486876542203210 0x675a4b38231801 4 (by decide +kernel) (MirrorLayer.mirror 0x5a6b9b45599a6825574668785624022301 0xa5b6b95495a98652756486876542203210 s264 (by decide +kernel))

theorem s2105 : Excludes 12 6 26 0x373a5aab141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x373a5aab141519184668785641132301 0 [(52,0x0,0x34373a5aab141519184668785641132301),(53,0x0,0x35373a5aab141519184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(36,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(70,16,5,false,[]),(71,16,4,false,[]),(75,4,5,false,[4]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,21,22,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1983,s2060,trivial⟩

theorem s2106 : Excludes 12 6 26 0x7a3b5bab141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a3b5bab141519184668785641132301 0 [(71,0x0,0x477a3b5bab141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(52,16,4,false,[]),(53,16,16,false,[]),(54,16,21,true,[6]),(57,16,16,true,[9]),(58,16,7,false,[7]),(69,16,5,false,[4]),(70,16,5,false,[]),(74,16,4,false,[4]),(86,5,9,false,[5]),(89,16,18,false,[]),(90,5,9,false,[5]),(105,20,21,true,[9]),(106,21,10,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2061,trivial⟩

theorem s2107 : Excludes 12 6 26 0x3a5a7aab141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5a7aab141519184668785641132301 0 [(71,0x0,0x3a5a477aab141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(37,16,21,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(52,16,4,false,[]),(53,16,16,false,[]),(54,21,23,true,[6]),(57,16,4,true,[9]),(59,26,27,true,[11]),(69,16,16,false,[4]),(70,16,5,false,[]),(75,4,5,false,[4]),(86,5,9,false,[5]),(89,16,18,false,[]),(91,16,7,false,[7]),(105,20,21,true,[9]),(107,21,23,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1984,trivial⟩

theorem s2108 : Excludes 12 6 26 0xab3b3a37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0xab3b3a37571519184668785641132301 0 [(19,0x0,0xab133b3a37571519184668785641132301),(20,0x0,0xab3b3a3757141519184668785641132301),(52,0x0,0xab343b3a37571519184668785641132301),(53,0x0,0xab353b3a37571519184668785641132301),(69,0x0,0xab453b3a37571519184668785641132301),(74,0x342402,0xaab343a37571519184668785641132301),(107,0x0,0x6bab3b3a37571519184668785641132301),(155,0x0,0x9bab3b3a37571519184668785641132301)] [] [(2,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s1985,s2053,s2065,s1986,s2066,s2027,s2067,s2068,trivial⟩

theorem s2109 : Excludes 12 6 26 0x6bab3a37571519184668785641132301 :=
  ChargeStep.useChild 0x6bab3a37571519184668785641132301 0x673a133b9b45599a184668785641132301 0x9a8a78693916 4 (by decide +kernel) (s2040)

theorem s2110 : Excludes 12 6 26 0x9bab3a37571519184668785641132301 :=
  ChargeStep.useChild 0x9bab3a37571519184668785641132301 0x9bab343a37571519184668785641132301 0x34 4 (by decide +kernel) (s2064)

theorem s2111 : Excludes 12 6 26 0x3aab4537571519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3aab4537571519184668785641132301 0 [(19,0x0,0x133aab4537571519184668785641132301),(53,0x0,0x353aab4537571519184668785641132301),(171,0x0,0xab453b3a37571519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,16,21,false,[]),(89,16,18,false,[]),(90,16,4,false,[]),(91,4,7,false,[5]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1987,s1988,s2066,trivial⟩

theorem s2112 : Excludes 12 6 26 0x133aab37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0x133aab37571519184668785641132301 0 [(52,0x0,0x343aab3757141519184668785641132301),(69,0x0,0x133aab4537571519184668785641132301),(171,0x0,0xab133b3a37571519184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(11,0,1,false,[0,4]),(35,16,5,false,[2]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(43,2,3,false,[2,4]),(54,5,6,false,[3,4]),(57,16,18,false,[]),(58,16,16,false,[]),(59,16,5,false,[]),(105,16,10,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,21,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1981,s1987,s1985,trivial⟩

theorem s2113 : Excludes 12 6 26 0x343aab37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0x343aab37571519184668785641132301 0 [(20,0x0,0x343aab3757141519184668785641132301),(69,0x0,0x353aab4537571519184668785641132301),(171,0x0,0xab343b3a37571519184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(36,16,4,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(70,16,10,false,[]),(73,16,18,false,[]),(74,0,1,false,[0]),(75,0,1,false,[0]),(105,16,10,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1981,s1988,s2065,trivial⟩

theorem s2114 : Excludes 12 6 26 0x353aab37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0x353aab37571519184668785641132301 0 [(20,0x0,0x353aab3757141519184668785641132301),(69,0x0,0x353aab4537571519184668785641132301),(171,0x0,0xab353b3a37571519184668785641132301)] [] [(2,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(11,0,1,false,[0,4]),(37,16,21,false,[2]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(43,2,3,false,[2,4]),(86,5,7,false,[1,5]),(89,16,18,false,[]),(90,16,16,false,[]),(91,16,7,false,[]),(105,16,10,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,21,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2054,s1988,s1986,trivial⟩

theorem s2115 : Excludes 12 6 26 0x3a4aab37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a4aab37571519184668785641132301 0 [(19,0x0,0x133a4aab37571519184668785641132301),(53,0x0,0x353a4aab37571519184668785641132301),(171,0x34,0xab4b343a37571519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(35,16,16,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(54,4,10,false,[3]),(57,16,18,false,[]),(59,0,1,false,[0]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1989,s1990,s2063,trivial⟩

theorem s2116 : Excludes 12 6 26 0x9b343b3a5a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b343b3a5a1519184668785641132301 0 [(71,0xab9b89796b5a4b38231701,0xb98a65b550a57562848698764254203210),(73,0x59453415,0x133a133b9b59499a184668785641132301),(121,0x0,0x799b343b3a5a1519184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(36,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(69,5,9,false,[1,4]),(70,21,23,true,[6]),(86,5,9,false,[1,5]),(87,5,9,false,[1,5]),(89,16,18,false,[]),(103,16,21,false,[]),(105,20,21,true,[9])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x9ba8565b055a5726486889672445022301 0xb98a65b550a57562848698764254203210 s2052 (by decide +kernel),s2038,s1991,trivial⟩

theorem s2117 : Excludes 12 6 26 0x177b453a5a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x177b453a5a1519184668785641132301 0 [(59,0xab8a7967574735271505,0x188b9b6a24499a04494668785624022301),(91,0x9a79675b4a36231801,0xb5a98972b797a560848698764254203210)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,21,23,true,[6]),(55,16,7,false,[]),(57,20,21,true,[9]),(86,5,9,false,[]),(87,16,5,false,[5]),(89,16,18,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,16,5,false,[]),(155,4,5,true,[11])]
    (by decide +kernel) ⟨s2042,MirrorLayer.mirror 0x5b9a98277b795a06486889672445022301 0xb5a98972b797a560848698764254203210 s2051 (by decide +kernel),trivial⟩

theorem s2118 : Excludes 12 6 26 0x4a3bab177a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x4a3bab177a1519184668785641132301 0 [(90,0x0,0x5a4a3bab177a1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,26,true,[5]),(54,16,26,true,[6]),(55,16,5,false,[]),(57,16,16,true,[9]),(58,16,4,false,[]),(86,23,9,false,[]),(87,16,7,false,[]),(89,16,18,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,16,7,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2069,trivial⟩

theorem s2119 : Excludes 12 6 26 0x5a3bab177a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5a3bab177a1519184668785641132301 0 [(69,0x0,0x455a3bab177a1519184668785641132301),(71,0x0,0x5a3bab477a141519184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(35,2,3,false,[2,4]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(54,16,26,true,[6]),(55,16,5,false,[]),(57,16,16,true,[9]),(58,16,26,true,[10]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(121,16,18,false,[]),(122,16,7,false,[]),(154,5,11,false,[5])]
    (by decide +kernel) ⟨s1992,s2058,trivial⟩

theorem s2120 : Excludes 12 6 26 0x3a5aab177a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5aab177a1519184668785641132301 0 [(69,0x0,0x453a5aab177a1519184668785641132301),(71,0x0,0x473a5aab7a141519184668785641132301),(155,0x0,0x9b3a5aab177a1519184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(35,2,3,false,[2,4]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(54,21,23,true,[6]),(55,16,7,false,[]),(57,5,11,false,[5]),(103,5,7,false,[6]),(105,20,21,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) ⟨s1993,s2059,s1994,trivial⟩

theorem s2121 : Excludes 12 6 26 0x455aab177a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x455aab177a1519184668785641132301 0 [(58,0x0,0x453a5aab177a1519184668785641132301),(59,0x0,0x455a3bab177a1519184668785641132301),(155,0x0,0x9b455aab177a1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(90,0,1,false,[0]),(103,5,7,false,[6]),(105,16,11,true,[3,9]),(106,20,21,true,[9,10]),(121,4,7,false,[]),(122,4,7,false,[]),(154,5,11,false,[])]
    (by decide +kernel) ⟨s1993,s1992,s138,trivial⟩

theorem s2122 : Excludes 12 6 26 0x9b5aab177a1519184668785641132301 :=
  ChargeStep.useChild 0x9b5aab177a1519184668785641132301 0xa5b6b95495a98652756486876542203210 0x675a4b38231801 4 (by decide +kernel) (MirrorLayer.mirror 0x5a6b9b45599a6825574668785624022301 0xa5b6b95495a98652756486876542203210 s264 (by decide +kernel))

theorem s2123 : Excludes 12 6 26 0x5a3bab477a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5a3bab477a1519184668785641132301 0 [(23,0x0,0x5a3bab477a141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,26,true,[6]),(55,16,4,false,[]),(57,16,16,true,[9]),(58,16,26,true,[10]),(103,16,21,false,[]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(121,16,18,false,[]),(122,4,7,false,[7]),(154,5,11,false,[1,5])]
    (by decide +kernel) ⟨s2058,trivial⟩

theorem s2124 : Excludes 12 6 26 0x3a5aab477a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5aab477a1519184668785641132301 0 [(23,0x0,0x473a5aab7a141519184668785641132301),(155,0x0,0x9b3a5aab477a1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(54,21,23,true,[6]),(55,4,7,false,[3]),(57,5,11,false,[1,5]),(103,16,21,false,[]),(105,20,21,true,[9]),(121,16,18,false,[])]
    (by decide +kernel) ⟨s2059,s1995,trivial⟩

theorem s2125 : Excludes 12 6 26 0x9b5aab477a1519184668785641132301 :=
  ChargeStep.useChild 0x9b5aab477a1519184668785641132301 0xa5b6b95495a98652756486876542203210 0x675a4b38231801 1 (by decide +kernel) (MirrorLayer.mirror 0x5a6b9b45599a6825574668785624022301 0xa5b6b95495a98652756486876542203210 s264 (by decide +kernel))

theorem s2126 : Excludes 12 6 26 0x5a4a3bab7a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5a4a3bab7a1519184668785641132301 0 [(23,0x0,0x5a4a3bab177a1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,16,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,26,true,[6]),(57,16,16,true,[9]),(58,16,26,true,[10]),(86,4,5,false,[1,5]),(89,16,18,false,[]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2069,trivial⟩

theorem s2127 : Excludes 12 6 26 0x455a3bab7a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x455a3bab7a1519184668785641132301 0 [(23,0x0,0x455a3bab177a1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,26,true,[6]),(57,16,16,true,[9]),(58,16,26,true,[10]),(86,16,11,false,[]),(89,16,18,false,[]),(90,0,1,false,[0]),(105,16,11,true,[9]),(106,20,21,true,[9,10]),(154,5,11,false,[1])]
    (by decide +kernel) ⟨s1992,trivial⟩

theorem s2128 : Excludes 12 6 26 0x453a5aab7a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x453a5aab7a1519184668785641132301 0 [(23,0x0,0x453a5aab177a1519184668785641132301),(155,0x0,0x9b453a5aab7a1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(53,16,4,false,[]),(54,21,23,true,[6]),(57,5,11,false,[1]),(86,16,11,false,[]),(89,16,18,false,[]),(105,16,11,true,[9])]
    (by decide +kernel) ⟨s1993,s2070,trivial⟩

theorem s2129 : Excludes 12 6 26 0x9b3a5aab7a1519184668785641132301 :=
  ChargeStep.useChild 0x9b3a5aab7a1519184668785641132301 0x9b3a5aab177a1519184668785641132301 0x0 1 (by decide +kernel) (s1994)

theorem s2130 : Excludes 12 6 26 0x373a5a4aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x373a5a4aab1519184668785641132301 0 [(19,0x0,0x13373a5a4aab1519184668785641132301),(53,0x0,0x35373a5a4aab1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(37,16,16,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(86,4,5,false,[1,5]),(87,16,16,false,[]),(89,16,18,false,[]),(91,0,1,false,[0]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,21,22,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1996,s1997,trivial⟩

theorem s2131 : Excludes 12 6 26 0x7a3b5b4aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a3b5b4aab1519184668785641132301 0 [(23,0x0,0x177a3b5b4aab1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,16,false,[]),(54,16,21,true,[6]),(57,16,16,true,[9]),(58,16,26,true,[10]),(86,5,9,false,[1,5]),(89,16,18,false,[]),(90,5,9,false,[1,5]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2071,trivial⟩

theorem s2132 : Excludes 12 6 26 0x5a177a4aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5a177a4aab1519184668785641132301 0 [(58,0x0,0x3a5a177a4aab1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,5,9,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(91,4,7,false,[]),(103,5,6,false,[6]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(121,4,7,false,[]),(123,4,5,false,[]),(154,16,4,true,[3,10]),(155,16,18,true,[3,11]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s1998,trivial⟩

theorem s2133 : Excludes 12 6 26 0x3a5a7a4aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5a7a4aab1519184668785641132301 0 [(23,0x0,0x3a5a177a4aab1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,21,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,21,23,true,[6]),(57,16,4,true,[9]),(59,26,27,true,[11]),(86,5,9,false,[1,5]),(89,16,18,false,[]),(91,4,7,false,[7]),(105,20,21,true,[9]),(107,21,23,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1998,trivial⟩

theorem s2134 : Excludes 12 6 26 0x13373a5aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x13373a5aab1519184668785641132301 0 [(52,0x0,0x34373a5aab141519184668785641132301),(69,0x0,0x4513373a5aab1519184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(35,16,9,false,[2]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(54,5,7,false,[3]),(55,16,16,false,[]),(57,16,18,false,[]),(59,5,7,false,[3]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,21,true,[9]),(123,21,22,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1983,s2072,trivial⟩

theorem s2135 : Excludes 12 6 26 0x34373a5aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x34373a5aab1519184668785641132301 0 [(20,0x0,0x34373a5aab141519184668785641132301),(69,0x0,0x4534373a5aab1519184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(36,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(70,16,21,false,[]),(71,0,1,false,[0]),(73,16,18,false,[]),(75,4,7,false,[4]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,21,22,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1983,s1999,trivial⟩

theorem s2136 : Excludes 12 6 26 0x35373a5aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x35373a5aab1519184668785641132301 0 [(20,0x0,0x35373a5aab141519184668785641132301),(69,0x0,0x4534373a5aab1519184668785641132301)] [] [(2,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(37,16,21,false,[2]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(86,21,10,false,[]),(87,16,16,false,[]),(89,16,18,false,[]),(91,16,7,false,[]),(103,20,23,true,[7,9]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,21,true,[9]),(123,21,22,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2060,s1999,trivial⟩

theorem s2137 : Excludes 12 6 26 0x45373a5aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x45373a5aab1519184668785641132301 0 [(19,0x0,0x4513373a5aab1519184668785641132301),(53,0x0,0x4534373a5aab1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(86,16,10,false,[]),(87,16,4,false,[]),(89,16,18,false,[]),(91,0,1,false,[0]),(103,20,23,true,[7,9]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,21,22,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2072,s1999,trivial⟩

theorem s2138 : Excludes 12 6 26 0x57453b5bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x57453b5bab1519184668785641132301 0 [(5,0x0,0x557453b5bab1519184668785641132301),(21,0x0,0x1557453b5bab1519184668785641132301),(37,0x2,0x557453b5bab1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,21,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,16,false,[]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,21,22,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2000,s2001,s2000,trivial⟩

theorem s2139 : Excludes 12 6 26 0x7a453b5bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a453b5bab1519184668785641132301 0 [(23,0x0,0x177a453b5bab1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,21,true,[6]),(57,16,16,true,[9]),(58,16,7,false,[7]),(86,5,9,false,[1]),(89,16,18,false,[]),(90,26,27,true,[10]),(105,20,21,true,[9]),(106,21,10,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2073,trivial⟩

theorem s2140 : Excludes 12 6 26 0x477a3b5bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x477a3b5bab1519184668785641132301 0 [(23,0x0,0x477a3b5bab141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,16,4,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,16,false,[]),(54,16,21,true,[6]),(55,16,4,false,[]),(57,16,16,true,[9]),(58,16,7,false,[]),(86,5,9,false,[1,5]),(87,16,16,false,[5]),(89,16,18,false,[]),(90,5,9,false,[1,5]),(103,16,21,false,[]),(105,16,10,true,[9]),(106,21,10,false,[]),(121,16,18,false,[]),(122,0,1,false,[0]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2061,trivial⟩

theorem s2141 : Excludes 12 6 26 0x557455bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x557455bab1519184668785641132301 1 [(55,0x0,0x370557455bab1519184668785641132301),(59,0x0,0x557453b5bab1519184668785641132301),(90,0x0,0x5a0557455bab1519184668785641132301),(155,0x0,0x9b0557455bab1519184668785641132301)] [] [(37,0,1,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,21,23,true,[6]),(87,0,1,false,[]),(89,20,21,true,[9]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,5,7,false,[1]),(122,21,22,true,[11]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2002,s2000,s2074,s2075,trivial⟩

theorem s2142 : Excludes 12 6 26 0x3757455bab1519184668785641132301 :=
  ChargeStep.useChild 0x3757455bab1519184668785641132301 0x370557455bab1519184668785641132301 0x45352302 5 (by decide +kernel) (s2002)

theorem s2143 : Excludes 12 6 26 0x9b477a5bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b477a5bab1519184668785641132301 0 [(23,0x0,0x9b477a5bab141519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,5,9,false,[1,5]),(87,4,5,false,[1,5]),(89,4,5,false,[1]),(90,5,9,false,[1,5]),(103,4,21,false,[]),(105,20,21,true,[9]),(106,21,10,false,[]),(121,4,7,false,[7]),(122,0,1,false,[0]),(154,25,26,true,[10])]
    (by decide +kernel) ⟨s2062,trivial⟩

theorem s2144 : Excludes 12 6 26 0x3a5a177aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5a177aab1519184668785641132301 0 [(59,0,0x3b3a5a177aab1519184668785641132301),(69,0x0,0x453a5a177aab1519184668785641132301),(71,0x0,0x3a5a477aab141519184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(35,2,3,false,[2,4]),(37,16,21,false,[2]),(38,2,3,false,[2,4]),(39,16,5,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(53,16,16,false,[]),(54,21,23,true,[6]),(55,16,16,false,[]),(57,16,21,true,[9]),(86,5,9,false,[5]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,16,7,false,[]),(103,5,6,false,[4,6]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,16,5,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨charge validSix 0x3b3a5a177aab1519184668785641132301 26 27 false 4 11 (by decide +kernel),s2003,s1984,trivial⟩

theorem s2145 : Excludes 12 6 26 0x455a177aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x455a177aab1519184668785641132301 0 [(58,0x0,0x453a5a177aab1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,5,9,false,[]),(87,4,5,false,[5]),(89,4,5,false,[]),(90,0,1,false,[0]),(91,4,7,false,[]),(103,5,6,false,[6]),(105,16,10,true,[3,9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(121,4,7,false,[]),(123,4,5,false,[]),(154,16,4,true,[3,10]),(155,16,18,true,[3,11]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s2003,trivial⟩

theorem s2146 : Excludes 12 6 26 0x3a5a477aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5a477aab1519184668785641132301 0 [(23,0x0,0x3a5a477aab141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,21,false,[2]),(38,2,3,false,[2]),(39,16,4,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,21,23,true,[6]),(55,16,4,false,[]),(57,16,4,true,[9]),(59,26,27,true,[11]),(86,5,9,false,[1,5]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,16,7,false,[]),(103,16,21,false,[]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,0,1,false,[0]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1984,trivial⟩

theorem s2147 : Excludes 12 6 26 0x453a5a7aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x453a5a7aab1519184668785641132301 0 [(23,0x0,0x453a5a177aab1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,21,23,true,[6]),(57,16,4,true,[9]),(59,26,27,true,[11]),(86,5,9,false,[1]),(89,16,18,false,[]),(91,4,7,false,[7]),(105,20,21,true,[9]),(107,21,23,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2003,trivial⟩

theorem s2148 : Excludes 12 6 26 0x17011aab455a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x17011aab455a19184668785641132301 1 [(21,0x0,0x1517011aab455a19184668785641132301),(59,0x0,0x3b17011aab455a19184668785641132301),(155,0x9b8b7969564b352a1608,0x63079794b3b995a9816486876514313210)] [] [(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[5]),(90,4,5,false,[5]),(103,16,17,true,[3,7]),(105,16,11,true,[3,9]),(106,21,23,true,[10]),(121,16,17,true,[3,9]),(122,16,17,true,[3,10]),(154,0,11,false,[1])]
    (by decide +kernel) ⟨s2076,s2077,MirrorLayer.mirror 0x367079493b9b599a184668785641132301 0x63079794b3b995a9816486876514313210 s242 (by decide +kernel),trivial⟩

theorem s2149 : Excludes 12 6 26 0x3b011aab455a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b011aab455a19184668785641132301 1 [(23,0x0,0x3b17011aab455a19184668785641132301)] [] [(18,0,1,false,[1]),(19,4,26,false,[]),(21,4,5,false,[1]),(22,21,23,true,[6]),(25,0,1,false,[]),(26,0,1,false,[]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,9,false,[]),(86,16,5,false,[]),(87,4,5,false,[5]),(89,16,18,false,[]),(90,4,5,false,[5]),(103,16,21,false,[]),(105,16,11,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,16,11,false,[])]
    (by decide +kernel) ⟨s2077,trivial⟩

theorem s2150 : Excludes 12 6 26 0x9b011aab455a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b011aab455a19184668785641132301 1 [(23,0x9b8b7969564b352a1608,0x63079794b3b995a9816486876514313210)] [] [(18,0,1,false,[1]),(21,4,5,false,[1]),(22,21,23,true,[6]),(25,0,1,false,[]),(26,0,1,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[5]),(90,4,5,false,[5]),(103,4,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,25,26,true,[9]),(122,26,27,true,[10]),(154,25,26,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x367079493b9b599a184668785641132301 0x63079794b3b995a9816486876514313210 s242 (by decide +kernel),trivial⟩

theorem s2151 : Excludes 12 6 26 0x1417011aab5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x1417011aab5a19184668785641132301 2 [(59,0x0,0x3b1417011aab5a19184668785641132301),(69,0x0,0x1517011aab455a19184668785641132301),(155,0x0,0x9b1417011aab5a19184668785641132301)] [] [(36,0,1,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(70,0,1,false,[4]),(71,0,1,false,[]),(73,0,1,false,[]),(74,0,1,false,[]),(103,16,17,true,[3,7]),(105,0,11,true,[9]),(106,21,23,true,[10]),(121,16,17,true,[3,9]),(122,16,17,true,[3,10]),(154,0,11,false,[])]
    (by decide +kernel) ⟨s2078,s2076,s2079,trivial⟩

theorem s2152 : Excludes 12 6 26 0x1517011aab5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x1517011aab5a19184668785641132301 2 [(59,0x0,0x3b1517011aab5a19184668785641132301),(69,0x0,0x1517011aab455a19184668785641132301),(155,0x9b6b594738231b08,0x7187657672a7b6ba956486876542203210)] [] [(37,2,3,false,[2,4]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,2,3,false,[2,4]),(42,2,3,false,[2,4]),(86,5,7,false,[5]),(87,4,5,false,[4]),(89,5,7,false,[5]),(90,5,7,false,[5]),(103,16,17,true,[3,7]),(105,0,11,true,[9]),(106,21,23,true,[10]),(121,16,17,true,[3,9]),(122,16,17,true,[3,10]),(154,0,11,false,[])]
    (by decide +kernel) ⟨s2080,s2076,MirrorLayer.mirror 0x17785667277a6bab594668785624022301 0x7187657672a7b6ba956486876542203210 s2048 (by decide +kernel),trivial⟩

theorem s2153 : Excludes 12 6 26 0x3b17011aab5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b17011aab5a19184668785641132301 1 [(20,0x0,0x3b1417011aab5a19184668785641132301),(21,0x0,0x3b1517011aab5a19184668785641132301),(69,0x0,0x3b17011aab455a19184668785641132301)] [] [(35,2,3,false,[2,4]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(54,16,26,true,[6]),(55,16,17,true,[7]),(57,16,16,true,[9]),(58,16,9,false,[]),(103,16,17,true,[7]),(105,16,11,true,[9]),(106,21,23,true,[10]),(121,16,17,true,[9]),(122,16,17,true,[10]),(154,0,11,false,[1])]
    (by decide +kernel) ⟨s2078,s2080,s2077,trivial⟩

theorem s2154 : Excludes 12 6 26 0x11a4a3bab5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x11a4a3bab5a19184668785641132301 1 [(23,0x0,0x17011a4a3bab5a19184668785641132301)] [] [(18,0,1,false,[1]),(19,4,26,false,[]),(22,21,23,true,[6]),(25,0,1,false,[]),(26,0,1,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,26,true,[10]),(103,16,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,4,11,false,[])]
    (by decide +kernel) ⟨s2081,trivial⟩

theorem s2155 : Excludes 12 6 26 0x133a5a011aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x133a5a011aab19184668785641132301 1 [(123,0,0x7b133a5a011aab19184668785641132301),(20,0x0,0x14133a5a011aab19184668785641132301),(69,0x0,0x45133a5a011aab19184668785641132301)] [] [(18,0,1,false,[1,4]),(22,0,1,false,[1,4]),(23,0,1,false,[1,4]),(25,0,1,false,[4]),(27,0,1,false,[4]),(35,2,3,false,[2,4]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(54,16,17,true,[6]),(55,16,17,true,[7]),(57,16,16,true,[9]),(59,16,17,true,[11]),(103,16,21,false,[]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨charge validSix 0x7b133a5a011aab19184668785641132301 26 27 false 4 11 (by decide +kernel),s2004,s2005,trivial⟩

theorem s2156 : Excludes 12 6 26 0x373a5a011aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x373a5a011aab19184668785641132301 1 [(123,0,0x7b373a5a011aab19184668785641132301),(23,0x0,0x37133a5a011aab19184668785641132301),(52,0x0,0x34373a5a011aab19184668785641132301),(53,0x0,0x35373a5a011aab19184668785641132301),(69,0x0,0x45373a5a011aab19184668785641132301)] [] [(18,0,1,false,[1,4]),(22,21,23,true,[6]),(25,0,1,false,[4]),(27,0,1,false,[4]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(103,20,23,true,[7,9]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,21,true,[9]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨charge validSix 0x7b373a5a011aab19184668785641132301 0 1 false 4 11 (by decide +kernel),s2032,s2006,s2083,s2007,trivial⟩

theorem s2157 : Excludes 12 6 26 0x453a5a011aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x453a5a011aab19184668785641132301 1 [(19,0x0,0x45133a5a011aab19184668785641132301),(23,0x57,0x473a7a15011aab19184668785641132301),(55,0x0,0x45373a5a011aab19184668785641132301)] [] [(18,0,1,false,[1]),(21,4,5,false,[1]),(22,21,23,true,[6]),(25,0,1,false,[]),(27,0,1,false,[]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,21,23,true,[6]),(57,5,10,false,[]),(59,5,9,false,[]),(86,16,5,false,[]),(87,16,4,false,[5]),(89,16,18,false,[]),(91,4,5,false,[5]),(103,16,21,false,[]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2005,s2082,s2007,trivial⟩

theorem s2158 : Excludes 12 6 26 0x373a5a141aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x373a5a141aab19184668785641132301 0 [(52,0x0,0x34373a5a141aab19184668785641132301),(53,0x0,0x35373a5a141aab19184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(36,0,1,false,[0,2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(70,16,4,false,[4]),(71,16,4,false,[]),(75,0,1,false,[0]),(103,20,23,true,[7,9]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2008,s2084,trivial⟩

theorem s2159 : Excludes 12 6 26 0x13373a5a1aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x13373a5a1aab19184668785641132301 0 [(123,0,0x7b13373a5a1aab19184668785641132301),(52,0x0,0x34373a5a141aab19184668785641132301),(69,0x0,0x4513373a5a1aab19184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(35,16,21,false,[2]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(54,16,7,false,[3]),(55,16,16,false,[]),(57,16,18,false,[]),(59,16,7,false,[]),(103,20,23,true,[7,9]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,21,true,[9]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨charge validSix 0x7b13373a5a1aab19184668785641132301 26 27 false 4 11 (by decide +kernel),s2008,s2009,trivial⟩

theorem s2160 : Excludes 12 6 26 0x34373a5a1aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x34373a5a1aab19184668785641132301 0 [(1,0x0,0x34373a5a011aab19184668785641132301),(18,0x1202,0x34373a5a011aab19184668785641132301),(20,0x0,0x34373a5a141aab19184668785641132301),(69,0x0,0x4534373a5a1aab19184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(36,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(70,16,21,false,[]),(71,0,1,false,[0]),(73,16,18,false,[]),(75,4,7,false,[4]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2006,s2006,s2008,s2010,trivial⟩

theorem s2161 : Excludes 12 6 26 0x35373a5a1aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x35373a5a1aab19184668785641132301 0 [(123,0,0x7b35373a5a1aab19184668785641132301),(1,0x0,0x35373a5a011aab19184668785641132301),(18,0x1202,0x35373a5a011aab19184668785641132301),(20,0x0,0x35373a5a141aab19184668785641132301),(69,0x0,0x4534373a5a1aab19184668785641132301)] [] [(2,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(37,16,9,false,[1,2]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(86,5,7,false,[5]),(87,16,16,false,[]),(89,16,18,false,[]),(91,5,7,false,[5]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,21,true,[9]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨charge validSix 0x7b35373a5a1aab19184668785641132301 26 27 false 4 11 (by decide +kernel),s2083,s2083,s2084,s2010,trivial⟩

theorem s2162 : Excludes 12 6 26 0x45373a5a1aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x45373a5a1aab19184668785641132301 0 [(1,0x0,0x45373a5a011aab19184668785641132301),(18,0x1202,0x45373a5a011aab19184668785641132301),(19,0x0,0x4513373a5a1aab19184668785641132301),(53,0x0,0x4534373a5a1aab19184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(86,16,5,false,[]),(87,16,4,false,[]),(89,16,18,false,[]),(91,4,5,false,[5]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2007,s2007,s2009,s2010,trivial⟩

theorem s2163 : Excludes 12 6 26 0x3a5a011a4aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5a011a4aab19184668785641132301 1 [(19,0x0,0x133a5a011a4aab19184668785641132301),(23,0x57,0x3a7a15011a4aab19184668785641132301),(55,0x0,0x373a5a011a4aab19184668785641132301)] [] [(18,0,1,false,[1]),(22,21,23,true,[6]),(25,0,1,false,[]),(27,0,1,false,[]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,21,23,true,[6]),(57,20,21,true,[9]),(59,26,27,true,[11]),(103,16,21,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2011,s2085,s2012,trivial⟩

theorem s2164 : Excludes 12 6 26 0x373a5a1a4aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x373a5a1a4aab19184668785641132301 0 [(1,0x0,0x373a5a011a4aab19184668785641132301),(18,0x1202,0x373a5a011a4aab19184668785641132301),(19,0x0,0x13373a5a1a4aab19184668785641132301),(53,0x0,0x35373a5a1a4aab19184668785641132301)] [] [(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,4,true,[9]),(123,26,27,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2012,s2012,s2013,s2014,trivial⟩

theorem s2165 : Excludes 12 6 26 0x133a7a5a4aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x133a7a5a4aab19184668785641132301 0 [(21,0x9b8a7a5a3a,0x133a4aab37571519184668785641132301),(23,0x0,0x17133a7a5a4aab19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,20,21,true,[6,9]),(57,16,4,true,[9]),(59,21,22,true,[11]),(105,20,21,true,[9]),(107,21,23,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s1989,s2015,trivial⟩

theorem s2166 : Excludes 12 6 26 0x133a7a455aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x133a7a455aab19184668785641132301 0 [(21,0x0,0x15133a7a455aab19184668785641132301),(23,0x0,0x17133a7a455aab19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,20,21,true,[6,9]),(57,16,4,true,[9]),(59,21,22,true,[11]),(86,16,5,false,[]),(89,16,18,false,[]),(91,0,1,false,[0]),(105,16,10,true,[9]),(107,21,23,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2016,s2086,trivial⟩

theorem s2167 : Excludes 12 6 26 0x14133a7a5aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x14133a7a5aab19184668785641132301 0 [(69,0x0,0x15133a7a455aab19184668785641132301),(71,0x0,0x4714133a7a5aab19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(52,0,1,false,[0]),(54,20,21,true,[6,9]),(57,16,4,true,[9]),(59,21,22,true,[11]),(70,16,9,false,[]),(75,4,9,false,[4]),(105,20,21,true,[9]),(107,21,23,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2016,s2017,trivial⟩

theorem s2168 : Excludes 12 6 26 0x15133a7a5aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x15133a7a5aab19184668785641132301 0 [(69,0x0,0x15133a7a455aab19184668785641132301),(71,0x0,0x4715133a7a5aab19184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(35,2,3,false,[2,4]),(37,16,9,false,[2]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(53,16,16,false,[]),(54,20,21,true,[6,9]),(57,16,21,true,[9]),(59,21,22,true,[11]),(86,5,7,false,[5,7]),(89,16,18,false,[]),(91,16,9,false,[]),(105,16,10,true,[9]),(107,21,23,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2016,s2018,trivial⟩

theorem s2169 : Excludes 12 6 26 0x17133a7a5aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x17133a7a5aab19184668785641132301 0 [(69,0x0,0x17133a7a455aab19184668785641132301),(71,0x0,0x4714133a7a5aab19184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(35,2,3,false,[2,4]),(38,2,3,false,[2,4]),(39,16,9,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(54,20,21,true,[6,9]),(55,16,16,false,[]),(57,16,21,true,[9]),(59,21,22,true,[11]),(103,5,7,false,[5,6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,5,7,false,[5]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2086,s2017,trivial⟩

theorem s2170 : Excludes 12 6 26 0x47133a7a5aab19184668785641132301 :=
  LayerReplay.replay validSix complete 0x47133a7a5aab19184668785641132301 0 [(21,0x0,0x4715133a7a5aab19184668785641132301),(23,0x0,0x4714133a7a5aab19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,4,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,20,21,true,[6,9]),(55,16,4,false,[]),(57,16,4,true,[9]),(59,21,22,true,[11]),(103,16,21,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,4,5,false,[5]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2018,s2017,trivial⟩

theorem s2171 : Excludes 12 6 26 0x11aab39451959184668785641132301 :=
  LayerReplay.replay validSix complete 0x11aab39451959184668785641132301 1 [(23,0xab9b79675747362715,0x591bab099b24499a684668785624022301),(122,0x9b,0x7a011a4a3bab5a19184668785641132301)] [] [(18,0,1,false,[1]),(19,18,21,false,[]),(21,4,5,false,[1]),(22,21,23,true,[6]),(26,0,1,false,[]),(27,0,1,false,[]),(35,16,21,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,16,21,true,[6]),(55,16,18,false,[]),(58,16,10,false,[]),(59,16,16,true,[11]),(86,16,5,false,[]),(87,4,5,false,[5]),(90,4,5,false,[5]),(91,4,5,false,[5]),(103,16,21,false,[]),(106,20,21,true,[10]),(107,21,23,true,[11]),(123,25,26,true,[11]),(171,5,9,false,[])]
    (by decide +kernel) ⟨s2049,s2031,trivial⟩

theorem s2172 : Excludes 12 6 26 0x577aab39451959184668785641132301 :=
  LayerReplay.replay validSix complete 0x577aab39451959184668785641132301 0 [(26,0x9b4515,0x5a4a3bab177a1519184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(19,16,16,false,[]),(22,21,23,true,[6]),(23,4,5,false,[1]),(27,25,26,true,[11]),(35,16,21,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(54,16,21,true,[6]),(55,16,18,false,[]),(58,16,4,true,[10]),(59,16,16,true,[11]),(103,5,6,false,[6]),(106,21,10,false,[]),(107,21,23,true,[11]),(122,4,5,false,[]),(123,4,5,false,[]),(171,16,7,false,[])]
    (by decide +kernel) ⟨s2069,trivial⟩

theorem s2173 : Excludes 12 6 26 0x3a9a577aab4559184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a9a577aab4559184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,16,21,false,[]),(19,4,25,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(25,7,10,false,[1]),(27,25,26,true,[11]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[2]),(43,2,3,false,[2]),(54,16,25,true,[6]),(55,16,4,false,[]),(57,16,16,false,[]),(59,16,25,true,[11]),(103,5,6,false,[6]),(105,21,10,false,[]),(107,21,23,true,[11]),(121,16,18,false,[7]),(123,4,5,false,[]),(155,16,7,false,[])]
    (by decide +kernel) trivial

theorem s2174 : Excludes 12 6 26 0x1b9b577aab4559184668785641132301 :=
  LayerReplay.replay validSix complete 0x1b9b577aab4559184668785641132301 0 [(23,0x685745382705,0x141b9b24b64aab04494668785624022301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(22,21,23,true,[6]),(25,25,26,true,[9]),(26,26,27,true,[10]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(103,5,6,false,[6]),(105,21,23,true,[9]),(106,21,10,false,[]),(121,5,7,false,[7]),(122,4,5,false,[]),(154,7,25,false,[])]
    (by decide +kernel) ⟨s2043,trivial⟩

theorem s2175 : Excludes 12 6 26 0x577a3b9bab4559184668785641132301 :=
  LayerReplay.replay validSix complete 0x577a3b9bab4559184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(19,4,25,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(25,25,26,true,[9]),(26,26,27,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(54,16,21,true,[6]),(55,16,4,false,[]),(57,16,16,false,[]),(58,16,7,false,[]),(103,5,6,false,[6]),(105,21,23,true,[9]),(106,21,10,false,[]),(121,5,7,false,[7]),(122,4,5,false,[]),(154,7,25,false,[])]
    (by decide +kernel) trivial

theorem s2176 : Excludes 12 6 26 0x15173b4a1bab59184668785641132301 :=
  LayerReplay.replay validSix complete 0x15173b4a1bab59184668785641132301 0 [(122,0x0,0x7a15173b4a1bab59184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,16,4,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(53,16,18,false,[]),(54,16,16,true,[6]),(55,16,18,false,[]),(57,16,16,true,[9]),(58,16,16,false,[]),(86,5,7,false,[5]),(87,16,5,false,[]),(89,16,7,false,[]),(90,5,7,false,[5]),(103,20,23,true,[7]),(105,21,23,true,[9]),(106,21,23,true,[10]),(121,25,26,true,[9]),(154,25,26,true,[10])]
    (by decide +kernel) ⟨s2087,trivial⟩

theorem s2177 : Excludes 12 6 26 0x1a7a39194aab59184668785641132301 :=
  LayerReplay.replay validSix complete 0x1a7a39194aab59184668785641132301 0 [(87,0x9b4515,0x5a4a3bab177a1519184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(18,16,21,false,[1]),(19,16,16,false,[]),(22,4,7,false,[1,7]),(27,4,7,false,[7]),(35,16,21,false,[]),(38,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(54,16,21,true,[6]),(58,16,4,true,[10]),(59,16,16,true,[11]),(106,20,21,true,[10]),(107,21,23,true,[11]),(171,23,24,true,[11])]
    (by decide +kernel) ⟨s2069,trivial⟩

theorem s2178 : Excludes 12 6 26 0x3a9a577a4aab59184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a9a577a4aab59184668785641132301 0 [(25,0x79,0x173a9a577a4aab59184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,16,21,false,[]),(19,4,25,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(27,25,26,true,[11]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,5,false,[2]),(41,16,21,false,[2]),(43,2,3,false,[2]),(54,16,25,true,[6]),(55,16,16,false,[]),(57,16,16,false,[]),(59,16,25,true,[11]),(103,5,6,false,[6]),(105,21,23,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[7]),(123,4,5,false,[]),(155,4,7,false,[])]
    (by decide +kernel) ⟨s2033,trivial⟩

theorem s2179 : Excludes 12 6 26 0x493b9b577aab59184668785641132301 :=
  LayerReplay.replay validSix complete 0x493b9b577aab59184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(19,4,25,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(25,25,26,true,[9]),(26,26,27,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,5,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(54,16,21,true,[6]),(55,16,16,false,[]),(57,16,4,false,[]),(58,16,7,false,[]),(103,5,6,false,[6]),(105,21,23,true,[9]),(106,21,10,false,[]),(121,5,7,false,[7]),(122,16,5,false,[]),(154,7,25,false,[])]
    (by decide +kernel) trivial

theorem s2180 : Excludes 12 6 26 0x566b6a19491a9a184668785641132301 :=
  LayerReplay.replay validSix complete 0x566b6a19491a9a184668785641132301 0 [(5,0x0,0x5566b6a19491a9a184668785641132301),(21,0x0,0x15566b6a19491a9a184668785641132301),(37,0x2,0x5566b6a19491a9a184668785641132301),(59,0xab897b695a4837231601,0xa975a5ba70978652756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(18,2,3,false,[1]),(22,4,5,false,[1,5]),(23,4,21,false,[1]),(27,4,9,false,[1]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(103,5,11,false,[5,6]),(105,5,11,false,[5,6]),(107,4,5,false,[5]),(121,7,11,false,[5,7]),(123,20,21,false,[]),(155,21,23,false,[])]
    (by decide +kernel) ⟨s2019,s2020,s2019,MirrorLayer.mirror 0x9a575aab07796825574668785624022301 0xa975a5ba70978652756486876542203210 s2046 (by decide +kernel),trivial⟩

theorem s2181 : Excludes 12 6 26 0x1779153a491a9a184668785641132301 :=
  LayerReplay.replay validSix complete 0x1779153a491a9a184668785641132301 0 [(91,0x59,0x9b1779153a491a9a184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,16,4,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,16,5,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(53,16,18,false,[]),(54,16,16,true,[6]),(55,16,16,false,[]),(57,16,18,false,[]),(59,16,18,true,[11]),(86,20,21,true,[6]),(87,16,7,false,[]),(89,25,26,true,[9]),(103,5,6,false,[6]),(105,21,23,true,[9]),(107,21,23,true,[11]),(121,16,5,false,[]),(123,5,7,false,[7]),(155,25,26,true,[11])]
    (by decide +kernel) ⟨s2035,trivial⟩

theorem s2182 : Excludes 12 6 26 0x1166b6a491a9a184668785641132301 :=
  LayerReplay.replay validSix complete 0x1166b6a491a9a184668785641132301 1 [(25,0xab9a7969574736231504,0x367079493b9b599a184668785641132301),(59,0x0,0x3b01166b6a491a9a184668785641132301),(105,0x0,0x6901166b6a491a9a184668785641132301)] [] [(18,0,1,false,[1]),(21,5,11,false,[1]),(22,0,1,false,[]),(23,7,11,false,[1]),(27,0,1,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(86,5,11,false,[5]),(87,5,11,false,[5]),(89,5,11,false,[5]),(91,20,23,false,[]),(103,7,11,false,[6]),(107,21,23,false,[]),(121,7,11,false,[7]),(123,20,21,false,[]),(155,21,23,false,[])]
    (by decide +kernel) ⟨s242,s2021,s2022,trivial⟩

theorem s2183 : Excludes 12 6 26 0x133b6b6a491a9a184668785641132301 :=
  LayerReplay.replay validSix complete 0x133b6b6a491a9a184668785641132301 0 [(22,0,0x16133b6b6a491a9a184668785641132301),(86,0,0x56133b6b6a491a9a184668785641132301),(103,0,0x67133b6b6a491a9a184668785641132301),(105,0,0x69133b6b6a491a9a184668785641132301),(21,0x9a796b574635231801,0x8550b5546a95a952756486876542203210),(23,0x9a6b594635231801,0x8550b5546a95a952756486876542203210),(25,0x9a7a6b594635231801,0x8550b5546a95a952756486876542203210),(87,0x9a896b584635231901,0x9550b5546a95a952756486876542203210),(89,0x9a897a6b584635231901,0x9550b5546a95a952756486876542203210),(121,0x89786b5a4635231901,0x9550b5546a95a952756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(18,2,3,false,[1]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(53,16,20,true,[5]),(54,16,16,false,[]),(55,16,20,true,[7]),(57,20,21,false,[])]
    (by decide +kernel) ⟨charge validSix 0x16133b6b6a491a9a184668785641132301 20 11 false 1 3 (by decide +kernel),charge validSix 0x56133b6b6a491a9a184668785641132301 20 11 false 5 3 (by decide +kernel),charge validSix 0x67133b6b6a491a9a184668785641132301 20 11 false 6 3 (by decide +kernel),charge validSix 0x69133b6b6a491a9a184668785641132301 20 11 false 6 3 (by decide +kernel),MirrorLayer.mirror 0x58055b45a6599a25574668785624022301 0x8550b5546a95a952756486876542203210 s2047 (by decide +kernel),MirrorLayer.mirror 0x58055b45a6599a25574668785624022301 0x8550b5546a95a952756486876542203210 s2047 (by decide +kernel),MirrorLayer.mirror 0x58055b45a6599a25574668785624022301 0x8550b5546a95a952756486876542203210 s2047 (by decide +kernel),MirrorLayer.mirror 0x59055b45a6599a25574668785624022301 0x9550b5546a95a952756486876542203210 s297 (by decide +kernel),MirrorLayer.mirror 0x59055b45a6599a25574668785624022301 0x9550b5546a95a952756486876542203210 s297 (by decide +kernel),MirrorLayer.mirror 0x59055b45a6599a25574668785624022301 0x9550b5546a95a952756486876542203210 s297 (by decide +kernel),trivial⟩

theorem s2184 : Excludes 12 6 26 0x5566b6a491a9a184668785641132301 :=
  LayerReplay.replay validSix complete 0x5566b6a491a9a184668785641132301 1 [(21,0xab695a4736231504,0x367079493b9b599a184668785641132301),(25,0x0,0x5566b6a19491a9a184668785641132301),(59,0x0,0x3b01166b6a491a9a184668785641132301),(89,0xab9a79694736231404,0x367079493b9b599a184668785641132301)] [] [(18,2,3,false,[1]),(22,5,11,false,[1]),(23,7,11,false,[1]),(27,21,23,false,[]),(37,0,1,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(86,0,1,false,[]),(87,7,11,false,[5]),(91,0,1,false,[]),(103,5,11,false,[6]),(105,5,11,false,[6]),(107,4,5,false,[]),(121,7,11,false,[7]),(123,20,21,false,[]),(155,21,23,false,[])]
    (by decide +kernel) ⟨s242,s2019,s2021,s242,trivial⟩

theorem s2185 : Excludes 12 6 26 0x3901171959499a184668785641132301 :=
  LayerReplay.replay validSix complete 0x3901171959499a184668785641132301 1 [(27,0x12,0x2b3901171959499a184668785641132301),(123,0x0,0x7b3901171959499a184668785641132301)] [] [(18,0,1,false,[1]),(19,18,21,false,[]),(22,21,23,true,[6]),(23,0,1,false,[]),(26,25,26,true,[10]),(35,16,21,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(54,16,21,true,[6]),(55,16,18,false,[]),(58,4,7,true,[10]),(59,4,7,true,[11]),(103,21,23,true,[7]),(106,21,23,true,[10]),(107,21,23,true,[11]),(122,25,26,true,[10]),(171,25,26,true,[11])]
    (by decide +kernel) ⟨s2036,s2088,trivial⟩

theorem s2186 : Excludes 12 6 26 0x133b391959499a184668785641132301 :=
  ChargeStep.useChild 0x133b391959499a184668785641132301 0x17133b391959499a184668785641132301 0x0 1 (by decide +kernel) (s2089)

theorem s2187 : Excludes 12 6 26 0x17133b9b59499a184668785641132301 :=
  ChargeStep.useChild 0x17133b9b59499a184668785641132301 0x1917133b9b59499a184668785641132301 0x0 1 (by decide +kernel) (s2023)

theorem s2188 : Excludes 12 6 26 0x36133b9b59499a184668785641132301 :=
  LayerReplay.replay validSix complete 0x36133b9b59499a184668785641132301 0 [(23,0x0,0x1736133b9b59499a184668785641132301),(25,0x896836231202,0x16b3b391959499a184668785641132301),(57,0x9a8a6845261305,0x121b6b6a9a684a04494668785624022301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,21,23,false,[]),(26,25,26,true,[10]),(35,2,3,false,[2]),(39,2,3,false,[2]),(41,16,23,false,[2]),(42,2,3,false,[2]),(55,20,21,false,[]),(58,21,23,true,[10]),(121,16,18,false,[7]),(122,25,26,true,[10]),(154,4,5,false,[5])]
    (by decide +kernel) ⟨s2090,s2037,s2041,trivial⟩

theorem s2189 : Excludes 12 6 26 0x3a133b9b59499a184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a133b9b59499a184668785641132301 0 [(23,0xab9a8b7968574836231b01,0xb98a65b550a57562848698764254203210),(25,0x59493914,0x459b343b3a5a1519184668785641132301),(55,0x0,0x373a133b9b59499a184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(18,2,3,false,[1]),(19,25,26,false,[]),(22,21,23,true,[6]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,23,false,[2]),(54,21,23,true,[6]),(57,5,6,false,[5]),(103,16,21,false,[]),(105,21,23,true,[9]),(121,16,18,false,[7])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x9ba8565b055a5726486889672445022301 0xb98a65b550a57562848698764254203210 s2052 (by decide +kernel),s2028,s2091,trivial⟩

theorem s2190 : Excludes 12 6 26 0x35373b9b59499a184668785641132301 :=
  LayerReplay.replay validSix complete 0x35373b9b59499a184668785641132301 0 [(25,0x59,0x1535373b9b59499a184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(21,16,18,false,[]),(22,21,23,true,[6]),(23,16,4,true,[7]),(26,25,26,true,[10]),(37,16,21,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,23,false,[2]),(42,2,3,false,[2]),(86,5,7,false,[5]),(87,16,16,false,[]),(89,16,18,false,[5]),(90,4,7,false,[]),(103,16,27,true,[7]),(105,21,23,true,[9]),(106,21,23,true,[10]),(121,16,16,false,[]),(122,16,27,true,[10]),(154,4,5,false,[])]
    (by decide +kernel) ⟨s2039,trivial⟩

theorem s2191 : Excludes 12 6 26 0x577a3bab59499a184668785641132301 :=
  LayerReplay.replay validSix complete 0x577a3bab59499a184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(19,4,25,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(25,25,26,true,[9]),(26,25,27,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,16,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(54,16,25,true,[6]),(55,16,4,false,[]),(57,16,25,true,[9]),(58,16,7,false,[]),(103,5,6,false,[6]),(105,21,23,true,[9]),(106,21,11,false,[]),(121,16,7,false,[]),(122,16,5,false,[]),(154,25,26,true,[10])]
    (by decide +kernel) trivial

theorem s2192 : Excludes 12 6 26 0x17133b9b45599a184668785641132301 :=
  ChargeStep.useChild 0x17133b9b45599a184668785641132301 0x1917133b9b45599a184668785641132301 0x0 1 (by decide +kernel) (s2024)

theorem s2193 : Excludes 12 6 26 0x36133b9b45599a184668785641132301 :=
  LayerReplay.replay validSix complete 0x36133b9b45599a184668785641132301 0 [(23,0x0,0x1736133b9b45599a184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,21,23,false,[]),(21,4,5,false,[1]),(25,5,9,false,[1]),(26,25,26,true,[10]),(35,2,3,false,[2]),(37,16,4,false,[2]),(39,2,3,false,[2]),(41,16,23,false,[2]),(42,2,3,false,[2]),(53,16,5,false,[]),(55,20,21,false,[]),(57,5,9,false,[3]),(58,21,23,true,[10]),(87,16,4,false,[5]),(89,16,18,false,[5]),(90,0,1,false,[0]),(121,16,18,false,[7]),(122,25,26,true,[10]),(154,16,5,false,[])]
    (by decide +kernel) ⟨s2092,trivial⟩

theorem s2194 : Excludes 12 6 26 0x3a133b9b45599a184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a133b9b45599a184668785641132301 0 [(23,0x6956463613,0x379b3b3a5a141519184668785641132301),(55,0x0,0x373a133b9b45599a184668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(18,2,3,false,[1]),(19,25,26,false,[]),(21,4,5,false,[1]),(22,21,23,true,[6]),(25,5,9,false,[1]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,23,false,[2]),(53,16,4,false,[]),(54,21,23,true,[6]),(57,16,5,false,[]),(86,16,5,false,[]),(87,16,4,false,[5]),(89,16,18,false,[5]),(103,16,21,false,[]),(105,5,9,false,[6]),(121,16,18,false,[7])]
    (by decide +kernel) ⟨s2026,s2093,trivial⟩

theorem s2195 : Excludes 12 6 26 0x35373b9b45599a184668785641132301 :=
  LayerReplay.replay validSix complete 0x35373b9b45599a184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(21,16,18,false,[]),(22,21,23,true,[6]),(23,16,4,true,[7]),(25,5,9,false,[1]),(26,25,26,true,[10]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,23,false,[2]),(42,2,3,false,[2]),(86,5,7,false,[]),(87,16,4,false,[]),(89,16,18,false,[5]),(90,4,7,false,[]),(103,16,27,true,[7]),(105,5,9,false,[6]),(106,21,23,true,[10]),(121,16,16,false,[]),(122,16,27,true,[10]),(154,16,5,false,[])]
    (by decide +kernel) trivial

theorem s2196 : Excludes 12 6 26 0x577a3bab45599a184668785641132301 :=
  LayerReplay.replay validSix complete 0x577a3bab45599a184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,21,false,[]),(19,4,25,false,[]),(22,21,23,true,[6]),(23,16,18,false,[]),(25,25,26,true,[9]),(26,25,27,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,4,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(54,16,25,true,[6]),(55,16,4,false,[]),(57,16,5,false,[]),(58,16,7,false,[]),(103,5,6,false,[6]),(105,23,9,false,[]),(106,21,11,false,[]),(121,4,7,false,[]),(122,4,5,false,[]),(154,25,26,true,[10])]
    (by decide +kernel) trivial

theorem s2197 : Excludes 12 6 26 0x1749133b9b599a184668785641132301 :=
  ChargeStep.useChild 0x1749133b9b599a184668785641132301 0x191749133b9b599a184668785641132301 0x0 1 (by decide +kernel) (s2025)

theorem s2198 : Excludes 12 6 26 0x1949133b9b599a184668785641132301 :=
  ChargeStep.useChild 0x1949133b9b599a184668785641132301 0x171949133b9b599a184668785641132301 0x0 1 (by decide +kernel) (s2094)

theorem s2199 : Excludes 12 6 26 0x3649133b9b599a184668785641132301 :=
  LayerReplay.replay validSix complete 0x3649133b9b599a184668785641132301 0 [(23,0xab9b8a795a4835291306,0x50a7b5547541a191816486876514313210),(25,0x9a897b6756483a291307,0x31759590b95295a9866486876542203210),(121,0xab8b7a675648372b1301,0xa975b770a7869552756486876542203210)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,21,23,false,[]),(26,25,26,true,[10]),(35,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(55,20,21,false,[]),(57,5,9,false,[5]),(58,21,23,true,[10]),(122,25,26,true,[10]),(154,4,5,false,[5])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x57a5b4557141a19184668785641132301 0x50a7b5547541a191816486876514313210 s140 (by decide +kernel),MirrorLayer.mirror 0x135759099b25599a684668785624022301 0x31759590b95295a9866486876542203210 s2050 (by decide +kernel),MirrorLayer.mirror 0x9a577b077a685925574668785624022301 0xa975b770a7869552756486876542203210 s2044 (by decide +kernel),trivial⟩

theorem s2200 : Excludes 12 6 26 0x7949133b9b599a184668785641132301 :=
  ChargeStep.useChild 0x7949133b9b599a184668785641132301 0x51b910a1ba54a591816486876514313210 0x9b897b6748352a1509 7 (by decide +kernel) (MirrorLayer.mirror 0x159b011aab455a19184668785641132301 0x51b910a1ba54a591816486876514313210 s2030 (by decide +kernel))

theorem s2201 : Excludes 12 6 26 0x7079493b9b599a184668785641132301 :=
  LayerReplay.replay validSix complete 0x7079493b9b599a184668785641132301 0 [(1,0xab9a897a5648362b1609,0x96a61091b194a1a9816486876514313210),(3,0xab9b7b6b561602,0x235057453a5a1519184668785641132301),(19,0x9b897b6748352a1509,0x51b910a1ba54a591816486876514313210),(25,0xab9b8b7a6b584937231601,0x659196a670a79552756486876542203210),(57,0xab7b6747342b07,0x5618588a277a7906486889672445022301)] [] [(2,0,1,false,[0]),(6,21,23,true,[6]),(9,0,1,false,[]),(10,25,26,true,[10]),(18,16,21,false,[]),(22,21,23,true,[6]),(26,25,26,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(54,21,23,true,[6]),(58,25,26,true,[10]),(105,21,23,true,[9]),(106,21,23,true,[10]),(154,25,26,true,[10])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x696a01191b491a9a184668785641132301 0x96a61091b194a1a9816486876514313210 s2034 (by decide +kernel),s2029,MirrorLayer.mirror 0x159b011aab455a19184668785641132301 0x51b910a1ba54a591816486876514313210 s2030 (by decide +kernel),MirrorLayer.mirror 0x5619696a077a5925574668785624022301 0x659196a670a79552756486876542203210 s2045 (by decide +kernel),s277,trivial⟩

theorem s2202 : Excludes 12 6 26 0x1b9b577aab4559384668785641132301 :=
  LayerReplay.replay validSix complete 0x1b9b577aab4559384668785641132301 0 [(23,0x0,0x171b9b577aab4559384668785641132301)] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,25,false,[]),(19,4,21,false,[]),(22,21,23,true,[6]),(25,16,18,false,[]),(26,26,27,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,26,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(54,16,4,false,[]),(55,16,16,false,[]),(57,16,21,true,[9]),(58,16,10,false,[]),(103,5,6,false,[6]),(105,21,23,true,[9]),(106,21,10,false,[]),(121,5,7,false,[7]),(122,4,5,false,[]),(154,7,25,false,[])]
    (by decide +kernel) ⟨s2095,trivial⟩

theorem s2203 : Excludes 12 6 26 0x3b9b577aab4559384668785641132301 :=
  LayerReplay.replay validSix complete 0x3b9b577aab4559384668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,16,false,[]),(19,16,16,true,[3]),(22,5,6,false,[]),(23,5,7,false,[]),(25,16,18,true,[9]),(26,16,18,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,26,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(54,16,21,true,[6]),(55,16,4,false,[]),(57,16,21,false,[]),(58,26,27,true,[10]),(103,5,6,false,[6]),(105,21,23,true,[9]),(106,21,10,false,[]),(121,5,7,false,[7]),(122,4,5,false,[]),(154,7,25,false,[])]
    (by decide +kernel) trivial

theorem s2204 : Excludes 12 6 26 0x3b9b577a4aab59384668785641132301 :=
  LayerReplay.replay validSix complete 0x3b9b577a4aab59384668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,16,false,[]),(19,16,16,true,[3]),(22,5,6,false,[]),(23,5,7,false,[1]),(25,16,18,true,[9]),(26,16,18,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,5,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(54,16,21,true,[6]),(55,16,4,false,[]),(57,16,21,false,[]),(58,26,27,true,[10]),(103,5,6,false,[6]),(105,21,23,true,[9]),(106,21,23,true,[10]),(121,5,7,false,[7]),(122,16,5,false,[]),(154,25,26,true,[10])]
    (by decide +kernel) trivial

theorem s2205 : Excludes 12 6 26 0x577a3bab45599a384668785641132301 :=
  LayerReplay.replay validSix complete 0x577a3bab45599a384668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,16,16,false,[]),(19,16,18,true,[3]),(22,5,6,false,[]),(23,5,7,false,[]),(25,16,18,true,[9]),(26,16,18,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,4,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(54,21,23,true,[6]),(55,16,4,false,[]),(57,25,26,true,[9]),(58,25,27,true,[10]),(103,5,6,false,[6]),(105,23,9,false,[]),(106,21,11,false,[]),(121,4,7,false,[]),(122,4,5,false,[]),(154,25,26,true,[10])]
    (by decide +kernel) trivial

theorem s2206 : Excludes 12 6 26 0x7b373a5a141519184668785641132301 :=
  early validSix 0x7b373a5a141519184668785641132301 0x373a5a141519184668785641132301 0 (123,16,26,true,[11]) (by decide +kernel)

theorem s2207 : Excludes 12 6 26 0x7b13373a5a1519184668785641132301 :=
  early validSix 0x7b13373a5a1519184668785641132301 0x13373a5a1519184668785641132301 0 (123,16,26,true,[11]) (by decide +kernel)

theorem s2208 : Excludes 12 6 26 0x7b34373a5a1519184668785641132301 :=
  early validSix 0x7b34373a5a1519184668785641132301 0x34373a5a1519184668785641132301 0 (123,16,26,true,[11]) (by decide +kernel)

theorem s2209 : Excludes 12 6 26 0x7b45373a5a1519184668785641132301 :=
  early validSix 0x7b45373a5a1519184668785641132301 0x45373a5a1519184668785641132301 0 (123,16,26,true,[11]) (by decide +kernel)

theorem s2210 : Excludes 12 6 26 0x579b5b4aab1519184668785641132301 :=
  early validSix 0x579b5b4aab1519184668785641132301 0x9b5b4aab1519184668785641132301 0 (87,5,9,false,[1,5]) (by decide +kernel)

theorem s2211 : Excludes 12 6 26 0x7a1a4a3bab5a19184668785641132301 :=
  early validSix 0x7a1a4a3bab5a19184668785641132301 0x1a4a3bab5a19184668785641132301 0 (122,26,27,true,[10]) (by decide +kernel)

theorem s2212 : Excludes 12 6 26 0x1a7a4a3bab5a19184668785641132301 :=
  early validSix 0x1a7a4a3bab5a19184668785641132301 0x7a4a3bab5a19184668785641132301 0 (26,26,27,true,[10]) (by decide +kernel)

theorem s2213 : Excludes 12 6 26 0x7a3b1a4a1bab59184668785641132301 :=
  early validSix 0x7a3b1a4a1bab59184668785641132301 0x3b1a4a1bab59184668785641132301 0 (122,26,27,true,[10]) (by decide +kernel)

theorem s2214 : Excludes 12 6 26 0x179a577a4aab59184668785641132301 :=
  early validSix 0x179a577a4aab59184668785641132301 0x9a577a4aab59184668785641132301 0 (23,5,7,false,[1]) (by decide +kernel)

theorem s2215 : Excludes 12 6 26 0x696b6a19491a9a184668785641132301 :=
  early validSix 0x696b6a19491a9a184668785641132301 0x6b6a19491a9a184668785641132301 0 (105,25,26,true,[9]) (by decide +kernel)

theorem s2216 : Excludes 12 6 26 0x9b79153a491a9a184668785641132301 :=
  early validSix 0x9b79153a491a9a184668785641132301 0x79153a491a9a184668785641132301 0 (155,25,26,true,[11]) (by decide +kernel)

theorem s2217 : Excludes 12 6 26 0x599a45a6599a25574668785624022301 :=
  early validSix 0x599a45a6599a25574668785624022301 0x9a45a6599a25574668785624022301 0 (89,5,6,false,[]) (by decide +kernel)

theorem s2218 : Excludes 12 6 26 0x568b8a277a7906486889672445022301 :=
  early validSix 0x568b8a277a7906486889672445022301 0x8b8a277a7906486889672445022301 0 (86,0,6,false,[5]) (by decide +kernel)

theorem s2219 : Excludes 12 6 26 0x3b3a3757141519184668785641132301 :=
  Frontier.carry false 0x173b3a39794557184668785641132301 0 0x8978674514 0x3b3a3757141519184668785641132301 (early validSix 0x173b3a39794557184668785641132301 0x3b3a39794557184668785641132301 0 (23,16,18,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2220 : Excludes 12 6 26 0xab3a3757141519184668785641132301 :=
  Frontier.carry false 0x1b343b3979599a184668785641132301 0 0x9a897857453413 0xab3a3757141519184668785641132301 (early validSix 0x1b343b3979599a184668785641132301 0x343b3979599a184668785641132301 0 (27,16,4,true,[11]) (by decide +kernel)) (by decide +kernel)

theorem s2221 : Excludes 12 6 26 0x7b5a477a141519184668785641132301 :=
  Frontier.carry false 0x179a577a4aab59184668785641132301 0 0x9b79594514 0x7b5a477a141519184668785641132301 (early validSix 0x179a577a4aab59184668785641132301 0x9a577a4aab59184668785641132301 0 (23,5,7,false,[1]) (by decide +kernel)) (by decide +kernel)

theorem s2222 : Excludes 12 6 26 0x5b7b477a141519184668785641132301 :=
  Frontier.carry false 0x179a577a4aab59184668785641132301 0 0xab9b79594514 0x5b7b477a141519184668785641132301 (early validSix 0x179a577a4aab59184668785641132301 0x9a577a4aab59184668785641132301 0 (23,5,7,false,[1]) (by decide +kernel)) (by decide +kernel)

theorem s2223 : Excludes 12 6 26 0xab7b477a141519184668785641132301 :=
  Frontier.carry false 0x6b19599b499a57184668785641132301 0 0x6a574514 0xab7b477a141519184668785641132301 (early validSix 0x6b19599b499a57184668785641132301 0x19599b499a57184668785641132301 0 (107,21,23,true,[11]) (by decide +kernel)) (by decide +kernel)

theorem s2224 : Excludes 12 6 26 0x5aab477a141519184668785641132301 :=
  Frontier.carry false 0x6aab4557141a19184668785641132301 0 0xab6756 0x5aab477a141519184668785641132301 (early validSix 0x6aab4557141a19184668785641132301 0xab4557141a19184668785641132301 0 (106,21,23,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s2225 : Excludes 12 6 26 0x477a5bab141519184668785641132301 :=
  Frontier.carry false 0x14199b577aab59184668785641132301 0 0x5745 0x477a5bab141519184668785641132301 (early validSix 0x14199b577aab59184668785641132301 0x199b577aab59184668785641132301 0 (20,25,26,true,[9,11]) (by decide +kernel)) (by decide +kernel)

theorem s2226 : Excludes 12 6 26 0x9b7a5bab141519184668785641132301 :=
  Frontier.carry false 0x169b7a4aab5a19184668785641132301 0 0x14 0x9b7a5bab141519184668785641132301 (early validSix 0x169b7a4aab5a19184668785641132301 0x9b7a4aab5a19184668785641132301 0 (22,21,23,true,[6]) (by decide +kernel)) (by decide +kernel)

theorem s2227 : Excludes 12 6 26 0x5a477aab141519184668785641132301 :=
  Frontier.carry false 0xa4b6b9b55295a9866486876542203210 0 0xab9a79695a4b38231801 0x5a477aab141519184668785641132301 (MirrorLayer.mirror 0x4a6b9b5b25599a684668785624022301 0xa4b6b9b55295a9866486876542203210 (early validSix 0x4a6b9b5b25599a684668785624022301 0x6b9b5b25599a684668785624022301 0 (74,5,6,false,[4]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s2228 : Excludes 12 6 26 0x4b343a37571519184668785641132301 :=
  Frontier.carry false 0x174b343a397957184668785641132301 0 0x8978 0x4b343a37571519184668785641132301 (early validSix 0x174b343a397957184668785641132301 0x4b343a397957184668785641132301 0 (23,16,18,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2229 : Excludes 12 6 26 0xab343a37571519184668785641132301 :=
  Frontier.carry false 0x1b343b3979599a184668785641132301 0 0x9a89785715 0xab343a37571519184668785641132301 (early validSix 0x1b343b3979599a184668785641132301 0x343b3979599a184668785641132301 0 (27,16,4,true,[11]) (by decide +kernel)) (by decide +kernel)

theorem s2230 : Excludes 12 6 26 0x453b3a37571519184668785641132301 :=
  Frontier.carry false 0x173b3a39794557184668785641132301 0 0x8978 0x453b3a37571519184668785641132301 (early validSix 0x173b3a39794557184668785641132301 0x3b3a39794557184668785641132301 0 (23,16,18,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2231 : Excludes 12 6 26 0xab453a37571519184668785641132301 :=
  Frontier.carry false 0x1b343b3979599a184668785641132301 0 0x9a8978573415 0xab453a37571519184668785641132301 (early validSix 0x1b343b3979599a184668785641132301 0x343b3979599a184668785641132301 0 (27,16,4,true,[11]) (by decide +kernel)) (by decide +kernel)

theorem s2232 : Excludes 12 6 26 0x4aab3a37571519184668785641132301 :=
  Frontier.carry false 0x1b343b3979599a184668785641132301 0 0x9a8978573415 0x4aab3a37571519184668785641132301 (early validSix 0x1b343b3979599a184668785641132301 0x343b3979599a184668785641132301 0 (27,16,4,true,[11]) (by decide +kernel)) (by decide +kernel)

theorem s2233 : Excludes 12 6 26 0x3b5b453a5a1519184668785641132301 :=
  Frontier.carry false 0x86b8a872a79760848698764254203210 0 0x9a897b675b4a38231901 0x3b5b453a5a1519184668785641132301 (MirrorLayer.mirror 0x688b8a277a7906486889672445022301 0x86b8a872a79760848698764254203210 (early validSix 0x688b8a277a7906486889672445022301 0x8b8a277a7906486889672445022301 0 (104,0,6,false,[6]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s2234 : Excludes 12 6 26 0x7b5b453a5a1519184668785641132301 :=
  Frontier.carry false 0x793b7b57141a19184668785641132301 0 0xab9a6a574515 0x7b5b453a5a1519184668785641132301 (early validSix 0x793b7b57141a19184668785641132301 0x3b7b57141a19184668785641132301 0 (121,16,18,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2235 : Excludes 12 6 26 0x177b5b455a1519184668785641132301 :=
  Frontier.carry false 0x199a577aab4559184668785641132301 0 0xab9b6b4514 0x177b5b455a1519184668785641132301 (early validSix 0x199a577aab4559184668785641132301 0x9a577aab4559184668785641132301 0 (25,7,10,false,[1]) (by decide +kernel)) (by decide +kernel)

theorem s2236 : Excludes 12 6 26 0x5a4aab177a1519184668785641132301 :=
  Frontier.carry false 0x6aab4557141a19184668785641132301 0 0xab6756 0x5a4aab177a1519184668785641132301 (early validSix 0x6aab4557141a19184668785641132301 0xab4557141a19184668785641132301 0 (106,21,23,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s2237 : Excludes 12 6 26 0x3a5a4aab7a1519184668785641132301 :=
  Frontier.carry false 0x84b8ba50759762848698764254203210 0 0x9a786a594b35231701 0x3a5a4aab7a1519184668785641132301 (MirrorLayer.mirror 0x488bab05577926486889672445022301 0x84b8ba50759762848698764254203210 (early validSix 0x488bab05577926486889672445022301 0x8bab05577926486889672445022301 0 (72,6,8,false,[4]) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem s2238 : Excludes 12 6 26 0x9b7a5b4aab1519184668785641132301 :=
  Frontier.carry false 0x1a9b1bab477957184668785641132301 0 0x695715 0x9b7a5b4aab1519184668785641132301 (early validSix 0x1a9b1bab477957184668785641132301 0x9b1bab477957184668785641132301 0 (26,20,21,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2239 : Excludes 12 6 26 0x5b177a4aab1519184668785641132301 :=
  Frontier.carry false 0x6a151aab455719184668785641132301 0 0xab67 0x5b177a4aab1519184668785641132301 (early validSix 0x6a151aab455719184668785641132301 0x151aab455719184668785641132301 0 (106,21,23,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s2240 : Excludes 12 6 26 0x177a3b5bab1519184668785641132301 :=
  Frontier.carry false 0x3b199b577aab59184668785641132301 0 0x5715 0x177a3b5bab1519184668785641132301 (charge validSix 0x3b199b577aab59184668785641132301 25 26 false 4 9 (by decide +kernel)) (by decide +kernel)

theorem s2241 : Excludes 12 6 26 0x1557455bab1519184668785641132301 :=
  Frontier.carry false 0x1a49099b24a6499a4668785624022301 0 0xab9b7968574738271505 0x1557455bab1519184668785641132301 (early validSix 0x1a49099b24a6499a4668785624022301 0x49099b24a6499a4668785624022301 0 (26,16,17,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s2242 : Excludes 12 6 26 0x9b17011aab5a19184668785641132301 :=
  Frontier.carry false 0x5a4619696bab04494668785624022301 0 0x9a897a6a5745382714 0x9b17011aab5a19184668785641132301 (early validSix 0x5a4619696bab04494668785624022301 0x4619696bab04494668785624022301 0 (90,5,6,false,[5]) (by decide +kernel)) (by decide +kernel)

theorem s2243 : Excludes 12 6 26 0x17011a4aab5a19184668785641132301 :=
  Frontier.carry false 0x6a15011a4aab19184668785641132301 0 0xab6756 0x17011a4aab5a19184668785641132301 (early validSix 0x6a15011a4aab19184668785641132301 0x15011a4aab19184668785641132301 0 (106,21,23,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s2244 : Excludes 12 6 26 0x7a1415011aab19184668785641132301 :=
  Frontier.carry false 0x57b477a141519184668785641132301 0 0xab1401 0x7a1415011aab19184668785641132301 (early validSix 0x57b477a141519184668785641132301 0x7b477a141519184668785641132301 0 (5,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2245 : Excludes 12 6 26 0x3a7a15011aab19184668785641132301 :=
  Frontier.carry false 0x7599b3a7a9a57184668785641132301 0 0x7967571505 0x3a7a15011aab19184668785641132301 (early validSix 0x7599b3a7a9a57184668785641132301 0x599b3a7a9a57184668785641132301 0 (7,0,1,false,[0,4]) (by decide +kernel)) (by decide +kernel)

theorem s2246 : Excludes 12 6 26 0x477a15011aab19184668785641132301 :=
  Frontier.carry false 0x7599b7a9a4557184668785641132301 0 0x796757451404 0x477a15011aab19184668785641132301 (early validSix 0x7599b7a9a4557184668785641132301 0x599b7a9a4557184668785641132301 0 (7,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2247 : Excludes 12 6 26 0x7a15011a4aab19184668785641132301 :=
  Frontier.carry false 0x57b477a141519184668785641132301 0 0xab01 0x7a15011a4aab19184668785641132301 (early validSix 0x57b477a141519184668785641132301 0x7b477a141519184668785641132301 0 (5,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2248 : Excludes 12 6 26 0x7a3917194aab59184668785641132301 :=
  Frontier.carry false 0x1a7a4a3bab5a19184668785641132301 0 0x9b17 0x7a3917194aab59184668785641132301 (early validSix 0x1a7a4a3bab5a19184668785641132301 0x7a4a3bab5a19184668785641132301 0 (26,26,27,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s2249 : Excludes 12 6 26 0x7a1a39194aab59184668785641132301 :=
  Frontier.carry false 0x7a1a4a3bab5a19184668785641132301 0 0x9b 0x7a1a39194aab59184668785641132301 (early validSix 0x7a1a4a3bab5a19184668785641132301 0x1a4a3bab5a19184668785641132301 0 (122,26,27,true,[10]) (by decide +kernel)) (by decide +kernel)

theorem s2250 : Excludes 12 6 26 0x3a191a7a4aab59184668785641132301 :=
  Frontier.carry false 0x793b7b57141a19184668785641132301 0 0xab6a574717 0x3a191a7a4aab59184668785641132301 (early validSix 0x793b7b57141a19184668785641132301 0x3b7b57141a19184668785641132301 0 (121,16,18,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2251 : Excludes 12 6 26 0x3b166b6a491a9a184668785641132301 :=
  Frontier.carry false 0x63b6b6a491a9a184668785641132301 0 0x563501 0x3b166b6a491a9a184668785641132301 (early validSix 0x63b6b6a491a9a184668785641132301 0x3b6b6a491a9a184668785641132301 0 (6,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2252 : Excludes 12 6 26 0x6b3b391959499a184668785641132301 :=
  Frontier.carry false 0x33b6b6a491a9a184668785641132301 0 0x9a796937251201 0x6b3b391959499a184668785641132301 (early validSix 0x33b6b6a491a9a184668785641132301 0x3b6b6a491a9a184668785641132301 0 (3,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2253 : Excludes 12 6 26 0xab3b391959499a184668785641132301 :=
  Frontier.carry false 0x13b6b6a491a9a184668785641132301 0 0x9a796939271205 0xab3b391959499a184668785641132301 (early validSix 0x13b6b6a491a9a184668785641132301 0x3b6b6a491a9a184668785641132301 0 (1,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2254 : Excludes 12 6 26 0x1b13397959499a184668785641132301 :=
  Frontier.carry false 0x7b1a1339794557184668785641132301 0 0xab6b 0x1b13397959499a184668785641132301 (early validSix 0x7b1a1339794557184668785641132301 0x1a1339794557184668785641132301 0 (123,5,7,false,[7]) (by decide +kernel)) (by decide +kernel)

theorem s2255 : Excludes 12 6 26 0x373b199b59499a184668785641132301 :=
  Frontier.carry false 0x173a4aab397957184668785641132301 0 0xab9a7a6b 0x373b199b59499a184668785641132301 (early validSix 0x173a4aab397957184668785641132301 0x3a4aab397957184668785641132301 0 (23,16,18,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2256 : Excludes 12 6 26 0xab453b3919599a184668785641132301 :=
  Frontier.carry false 0x33b6b6a491a9a184668785641132301 0 0x9a6737251201 0xab453b3919599a184668785641132301 (early validSix 0x33b6b6a491a9a184668785641132301 0x3b6b6a491a9a184668785641132301 0 (3,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2257 : Excludes 12 6 26 0x456b3b3919599a184668785641132301 :=
  Frontier.carry false 0x33b6b6a491a9a184668785641132301 0 0x9a6737251201 0x456b3b3919599a184668785641132301 (early validSix 0x33b6b6a491a9a184668785641132301 0x3b6b6a491a9a184668785641132301 0 (3,0,1,false,[0]) (by decide +kernel)) (by decide +kernel)

theorem s2258 : Excludes 12 6 26 0x133b397945599a184668785641132301 :=
  Frontier.carry false 0x7b1a1339794557184668785641132301 0 0xab6b3a 0x133b397945599a184668785641132301 (early validSix 0x7b1a1339794557184668785641132301 0x1a1339794557184668785641132301 0 (123,5,7,false,[7]) (by decide +kernel)) (by decide +kernel)

theorem s2259 : Excludes 12 6 26 0x14133b3979599a184668785641132301 :=
  Frontier.carry false 0x7b14133a7a5719184668785641132301 0 0xab9a5739 0x14133b3979599a184668785641132301 (early validSix 0x7b14133a7a5719184668785641132301 0x14133a7a5719184668785641132301 0 (123,5,7,false,[5,7]) (by decide +kernel)) (by decide +kernel)

theorem s2260 : Excludes 12 6 26 0x47133b3979599a184668785641132301 :=
  Frontier.carry false 0x7b133a7a455719184668785641132301 0 0xab9a5739 0x47133b3979599a184668785641132301 (early validSix 0x7b133a7a455719184668785641132301 0x133a7a455719184668785641132301 0 (123,5,7,false,[7]) (by decide +kernel)) (by decide +kernel)

theorem s2261 : Excludes 12 6 26 0x170779499b599a184668785641132301 :=
  Frontier.carry false 0x190117477a5719184668785641132301 0 0xab796b 0x170779499b599a184668785641132301 (early validSix 0x190117477a5719184668785641132301 0x117477a5719184668785641132301 0 (25,0,1,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2262 : Excludes 12 6 26 0x190779499b599a184668785641132301 :=
  Frontier.carry false 0x790117477a5719184668785641132301 0 0xab6b17 0x190779499b599a184668785641132301 (early validSix 0x790117477a5719184668785641132301 0x117477a5719184668785641132301 0 (121,4,10,false,[]) (by decide +kernel)) (by decide +kernel)

theorem s2263 : Excludes 12 6 26 0x3a3757141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a3757141519184668785641132301 0 [(59,0x0,0x3b3a3757141519184668785641132301),(171,0x0,0xab3a3757141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(52,16,5,false,[3]),(54,21,23,true,[6]),(57,16,18,false,[]),(70,16,5,false,[]),(74,16,4,false,[]),(75,4,5,false,[4]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s2219,s2220,trivial⟩

theorem s2264 : Excludes 12 6 26 0xab3757141519184668785641132301 :=
  LayerReplay.replay validSix complete 0xab3757141519184668785641132301 0 [(58,0x0,0x3aab3757141519184668785641132301),(59,0x0,0xab3a3757141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(52,16,4,false,[]),(54,21,23,true,[6]),(57,16,18,false,[]),(70,16,5,false,[]),(74,16,16,false,[4]),(75,4,5,false,[4]),(105,20,21,true,[9]),(106,21,23,true,[10]),(107,21,23,true,[11]),(154,20,21,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2096,s2220,trivial⟩

theorem s2265 : Excludes 12 6 26 0x7b3a5a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x7b3a5a141519184668785641132301 0 [(59,0x37,0x7b373a5a141519184668785641132301),(71,0x0,0x477b3a5a141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(52,16,4,false,[]),(53,16,16,false,[]),(54,21,23,true,[6]),(57,20,21,true,[9]),(69,16,5,false,[4]),(70,16,5,false,[]),(75,4,5,false,[4]),(86,5,9,false,[5]),(89,16,18,false,[]),(91,5,9,false,[5]),(105,20,21,true,[9]),(107,21,23,true,[11]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s2206,s2097,trivial⟩

theorem s2266 : Excludes 12 6 26 0x477b5a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x477b5a141519184668785641132301 0 [(58,0x0,0x477b3a5a141519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,5,9,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[]),(91,5,9,false,[5]),(103,5,7,false,[]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(121,4,7,false,[]),(122,4,7,false,[]),(123,4,5,false,[]),(154,20,21,true,[10]),(155,4,5,true,[11]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s2097,trivial⟩

theorem s2267 : Excludes 12 6 26 0x5a477a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5a477a141519184668785641132301 0 [(58,0x0,0x3a5a477a141519184668785641132301),(123,0x0,0x7b5a477a141519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(43,2,3,false,[2]),(86,5,9,false,[5]),(87,5,7,false,[5]),(89,4,5,false,[]),(91,5,9,false,[5]),(103,5,7,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,4,7,false,[]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s2098,s2221,trivial⟩

theorem s2268 : Excludes 12 6 26 0x7b477a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x7b477a141519184668785641132301 0 [(59,0x0,0x3b7b477a141519184668785641132301),(90,0x0,0x7b5a477a141519184668785641132301),(91,0x0,0x5b7b477a141519184668785641132301),(171,0x0,0xab7b477a141519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,23,9,false,[]),(87,4,5,false,[5]),(89,4,5,false,[]),(103,4,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(107,21,23,true,[11]),(121,4,7,false,[]),(122,4,5,false,[]),(154,4,5,true,[10]),(155,4,5,true,[11])]
    (by decide +kernel) ⟨s2099,s2221,s2222,s2223,trivial⟩

theorem s2269 : Excludes 12 6 26 0x3bab7a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab7a141519184668785641132301 0 [(71,0x0,0x3bab477a141519184668785641132301),(90,0x0,0x5a3bab7a141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(52,4,5,false,[3]),(53,16,26,true,[5]),(54,16,26,true,[6]),(57,16,16,true,[9]),(58,16,16,false,[]),(69,0,1,false,[0]),(70,16,5,false,[]),(74,16,16,false,[4]),(86,23,9,false,[]),(89,16,18,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2100,s2102,trivial⟩

theorem s2270 : Excludes 12 6 26 0x5aab7a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5aab7a141519184668785641132301 0 [(58,0x0,0x3a5aab7a141519184668785641132301),(59,0x0,0x5a3bab7a141519184668785641132301),(71,0x0,0x5aab477a141519184668785641132301),(155,0x0,0x9b5aab7a141519184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(70,4,5,false,[4]),(74,0,1,false,[0]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(154,5,11,false,[5])]
    (by decide +kernel) ⟨s2103,s2102,s2224,s2104,trivial⟩

theorem s2271 : Excludes 12 6 26 0x9bab7a141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x9bab7a141519184668785641132301 0 [(71,0x0,0x9bab477a141519184668785641132301),(90,0x0,0x9b5aab7a141519184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(69,0,1,false,[0]),(70,4,5,false,[4]),(73,4,5,false,[4]),(74,4,4,false,[4]),(86,23,9,false,[]),(89,5,26,false,[]),(105,20,23,true,[9]),(106,21,23,true,[10]),(154,20,21,false,[])]
    (by decide +kernel) ⟨s2101,s2104,trivial⟩

theorem s2272 : Excludes 12 6 26 0x3a5aab141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5aab141519184668785641132301 0 [(55,0x0,0x373a5aab141519184668785641132301),(123,0x0,0x3a5aab7a141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(52,16,4,false,[]),(54,21,23,true,[6]),(57,5,10,false,[5]),(59,5,9,false,[5]),(70,16,5,false,[]),(71,16,4,false,[4]),(75,4,5,false,[4]),(103,16,21,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2105,s2103,trivial⟩

theorem s2273 : Excludes 12 6 26 0x3b5bab141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b5bab141519184668785641132301 0 [(122,0x0,0x7a3b5bab141519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(52,16,4,false,[]),(53,16,16,false,[]),(54,16,21,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,16,false,[]),(69,16,5,false,[4]),(70,16,5,false,[]),(71,16,4,false,[4]),(74,16,16,false,[4]),(86,5,9,false,[5]),(87,5,9,false,[5]),(89,16,18,false,[]),(90,21,22,false,[]),(103,16,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2106,trivial⟩

theorem s2274 : Excludes 12 6 26 0x7a5bab141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a5bab141519184668785641132301 0 [(59,0x0,0x7a3b5bab141519184668785641132301),(71,0x0,0x477a5bab141519184668785641132301),(155,0x0,0x9b7a5bab141519184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(69,4,5,false,[4]),(70,4,5,false,[4]),(74,4,4,false,[4]),(86,5,9,false,[5]),(89,4,5,false,[4]),(90,5,9,false,[5]),(105,20,21,true,[9]),(106,21,10,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2106,s2225,s2226,trivial⟩

theorem s2275 : Excludes 12 6 26 0x9b5bab141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b5bab141519184668785641132301 0 [(122,0x0,0x9b7a5bab141519184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(69,4,5,false,[4]),(70,4,5,false,[4]),(71,4,4,false,[4]),(73,0,1,false,[0]),(74,4,4,false,[4]),(86,5,9,false,[5]),(87,5,9,false,[5]),(89,4,5,false,[4]),(90,21,22,false,[]),(103,4,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,25,26,true,[9]),(154,20,21,false,[])]
    (by decide +kernel) ⟨s2226,trivial⟩

theorem s2276 : Excludes 12 6 26 0x5a7aab141519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5a7aab141519184668785641132301 0 [(58,0x0,0x3a5a7aab141519184668785641132301),(71,0x0,0x5a477aab141519184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(36,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(69,4,4,false,[4]),(70,4,5,false,[4]),(74,0,1,false,[0]),(75,4,5,false,[4]),(86,5,9,false,[5]),(89,4,5,false,[4]),(91,4,7,false,[7]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[3,10]),(155,16,18,true,[3,11]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s2107,s2227,trivial⟩

theorem s2277 : Excludes 12 6 26 0x343a37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0x343a37571519184668785641132301 0 [(75,0x0,0x4b343a37571519184668785641132301),(171,0x0,0xab343a37571519184668785641132301)] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(70,21,23,true,[6]),(73,16,18,false,[]),(74,0,1,false,[0]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s2228,s2229,trivial⟩

theorem s2278 : Excludes 12 6 26 0x453a37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0x453a37571519184668785641132301 0 [(59,0x0,0x453b3a37571519184668785641132301),(171,0x0,0xab453a37571519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(53,16,7,false,[3]),(54,21,23,true,[6]),(57,16,18,false,[]),(86,16,21,false,[]),(89,16,18,false,[]),(90,16,4,false,[]),(91,4,7,false,[5]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[10]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s2230,s2231,trivial⟩

theorem s2279 : Excludes 12 6 26 0xab3a37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0xab3a37571519184668785641132301 0 [(20,0x0,0xab3a3757141519184668785641132301),(52,0x0,0xab343a37571519184668785641132301),(58,0x0,0xab3b3a37571519184668785641132301),(69,0x0,0xab453a37571519184668785641132301),(74,0x0,0x4aab3a37571519184668785641132301),(107,0x0,0x6bab3a37571519184668785641132301),(155,0x0,0x9bab3a37571519184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(35,2,3,false,[2,4]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(54,21,23,true,[6]),(57,16,18,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2220,s2229,s2108,s2231,s2232,s2109,s2110,trivial⟩

theorem s2280 : Excludes 12 6 26 0xab4537571519184668785641132301 :=
  LayerReplay.replay validSix complete 0xab4537571519184668785641132301 0 [(58,0x0,0x3aab4537571519184668785641132301),(59,0x0,0xab453a37571519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,21,23,true,[6]),(57,16,18,false,[]),(86,16,21,false,[]),(89,16,18,false,[]),(90,16,16,false,[5]),(91,4,7,false,[5]),(105,20,21,true,[9]),(106,21,23,true,[10]),(107,21,23,true,[11]),(154,20,21,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2111,s2231,trivial⟩

theorem s2281 : Excludes 12 6 26 0x3aab37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3aab37571519184668785641132301 0 [(19,0x0,0x133aab37571519184668785641132301),(20,0x0,0x3aab3757141519184668785641132301),(52,0x0,0x343aab37571519184668785641132301),(53,0x0,0x353aab37571519184668785641132301),(69,0x0,0x3aab4537571519184668785641132301),(171,0x0,0xab3b3a37571519184668785641132301)] [] [(2,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(11,0,1,false,[0,4]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(43,2,3,false,[2,4]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,21,true,[10]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2112,s2096,s2113,s2114,s2111,s2108,trivial⟩

theorem s2282 : Excludes 12 6 26 0x4aab37571519184668785641132301 :=
  LayerReplay.replay validSix complete 0x4aab37571519184668785641132301 0 [(58,0x0,0x3a4aab37571519184668785641132301),(59,0x0,0x4aab3a37571519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(43,2,3,false,[2]),(54,21,23,true,[6]),(57,16,18,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(107,21,23,true,[11]),(154,20,21,true,[10]),(155,16,18,true,[11]),(171,0,1,false,[0])]
    (by decide +kernel) ⟨s2115,s2232,trivial⟩

theorem s2283 : Excludes 12 6 26 0x5b453a5a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5b453a5a1519184668785641132301 0 [(55,0xab9a897b675b4a36231901,0x65b8a872a79760848698764254203210),(59,0x0,0x3b5b453a5a1519184668785641132301),(123,0x0,0x7b5b453a5a1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,16,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,21,23,true,[6]),(57,20,21,true,[9]),(86,4,5,false,[1,5]),(87,16,16,false,[5]),(89,16,18,false,[]),(103,16,21,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨MirrorLayer.mirror 0x568b8a277a7906486889672445022301 0x65b8a872a79760848698764254203210 s2218 (by decide +kernel),s2233,s2234,trivial⟩

theorem s2284 : Excludes 12 6 26 0x7b453a5a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x7b453a5a1519184668785641132301 0 [(23,0x0,0x177b453a5a1519184668785641132301),(59,0x37,0x7b45373a5a1519184668785641132301),(91,0x0,0x7b5b453a5a1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,21,23,true,[6]),(57,20,21,true,[9]),(86,5,9,false,[1]),(89,16,18,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s2117,s2209,s2234,trivial⟩

theorem s2285 : Excludes 12 6 26 0x177b3a5a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x177b3a5a1519184668785641132301 0 [(59,0x5737,0x7b13373a5a1519184668785641132301),(69,0x0,0x177b453a5a1519184668785641132301),(71,0x0,0x477b3a5a141519184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(35,2,3,false,[2,4]),(37,2,3,false,[2,4]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(53,16,16,false,[]),(54,21,23,true,[6]),(55,16,7,false,[]),(57,20,21,true,[9]),(86,5,9,false,[5]),(87,16,5,false,[5]),(89,16,18,false,[]),(91,5,9,false,[5]),(103,5,7,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,16,5,false,[]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s2207,s2117,s2097,trivial⟩

theorem s2286 : Excludes 12 6 26 0x477b3a5a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x477b3a5a1519184668785641132301 0 [(23,0x0,0x477b3a5a141519184668785641132301),(59,0x4737,0x7b34373a5a1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,21,23,true,[6]),(55,4,7,false,[3]),(57,20,21,true,[9]),(86,5,9,false,[1,5]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,5,9,false,[1,5]),(103,16,21,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,0,1,false,[0]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s2097,s2208,trivial⟩

theorem s2287 : Excludes 12 6 26 0x177b455a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x177b455a1519184668785641132301 0 [(58,0x0,0x177b453a5a1519184668785641132301),(91,0x0,0x177b5b455a1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,5,9,false,[]),(87,4,5,false,[5]),(89,4,5,false,[]),(90,0,1,false,[0]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(121,4,7,false,[]),(122,4,7,false,[]),(123,4,5,false,[]),(154,20,21,true,[10]),(155,4,5,true,[11]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s2117,s2235,trivial⟩

theorem s2288 : Excludes 12 6 26 0x3a5a177a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5a177a1519184668785641132301 0 [(69,0x57,0x3a5a477a141519184668785641132301),(71,0x0,0x3a5a477a141519184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(35,2,3,false,[2,4]),(37,2,3,false,[2,4]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(53,16,16,false,[]),(54,16,26,true,[6]),(55,16,16,false,[]),(57,16,21,true,[9]),(59,16,26,true,[11]),(86,5,9,false,[5]),(87,5,7,false,[5]),(89,16,18,false,[]),(91,5,9,false,[5]),(103,5,7,false,[6]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,5,7,false,[7]),(155,20,21,true,[11])]
    (by decide +kernel) ⟨s2098,s2098,trivial⟩

theorem s2289 : Excludes 12 6 26 0x3bab177a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab177a1519184668785641132301 0 [(71,0x0,0x3bab477a141519184668785641132301),(74,0x0,0x4a3bab177a1519184668785641132301),(90,0x0,0x5a3bab177a1519184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(35,2,3,false,[2,4]),(37,2,3,false,[2,4]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(53,16,26,true,[5]),(54,16,26,true,[6]),(55,16,5,false,[]),(57,16,16,true,[9]),(58,16,16,false,[]),(86,23,9,false,[]),(87,16,7,false,[]),(89,16,18,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,16,7,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2100,s2118,s2119,trivial⟩

theorem s2290 : Excludes 12 6 26 0x4aab177a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x4aab177a1519184668785641132301 0 [(59,0x0,0x4a3bab177a1519184668785641132301),(90,0x0,0x5a4aab177a1519184668785641132301),(155,0x0,0x9bab477a141519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,23,9,false,[]),(87,4,7,false,[]),(89,4,5,false,[]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,4,7,false,[]),(122,4,7,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2118,s2236,s2101,trivial⟩

theorem s2291 : Excludes 12 6 26 0x5aab177a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5aab177a1519184668785641132301 0 [(58,0x0,0x3a5aab177a1519184668785641132301),(59,0x0,0x5a3bab177a1519184668785641132301),(69,0x0,0x455aab177a1519184668785641132301),(71,0x0,0x5aab477a141519184668785641132301),(155,0x0,0x9b5aab177a1519184668785641132301)] [] [(2,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,2,3,false,[2,4]),(42,2,3,false,[2,4]),(103,5,7,false,[6]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(121,4,7,false,[4]),(122,4,7,false,[4]),(154,5,11,false,[5])]
    (by decide +kernel) ⟨s2120,s2119,s2121,s2224,s2122,trivial⟩

theorem s2292 : Excludes 12 6 26 0x9bab177a1519184668785641132301 :=
  ChargeStep.useChild 0x9bab177a1519184668785641132301 0x9bab477a141519184668785641132301 0x0 4 (by decide +kernel) (s2101)

theorem s2293 : Excludes 12 6 26 0x3bab477a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab477a1519184668785641132301 0 [(23,0x0,0x3bab477a141519184668785641132301),(90,0x0,0x5a3bab477a1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,26,true,[5]),(54,16,26,true,[6]),(55,16,4,false,[]),(57,16,16,true,[9]),(58,16,16,false,[]),(86,23,9,false,[1]),(87,4,7,false,[5]),(89,16,18,false,[]),(103,16,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,16,7,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2100,s2123,trivial⟩

theorem s2294 : Excludes 12 6 26 0x9bab477a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x9bab477a1519184668785641132301 0 [(23,0x0,0x9bab477a141519184668785641132301),(90,0x0,0x9b5aab477a1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,23,9,false,[1]),(87,4,7,false,[5]),(89,5,26,false,[1]),(103,4,21,false,[]),(105,20,23,true,[9]),(106,21,23,true,[10]),(121,4,7,false,[7]),(122,4,7,false,[7]),(154,20,21,false,[])]
    (by decide +kernel) ⟨s2101,s2125,trivial⟩

theorem s2295 : Excludes 12 6 26 0x4a3bab7a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x4a3bab7a1519184668785641132301 0 [(23,0x0,0x4a3bab177a1519184668785641132301),(90,0x0,0x5a4a3bab7a1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,26,true,[5]),(54,16,26,true,[6]),(57,16,16,true,[9]),(58,16,4,false,[]),(86,23,9,false,[1]),(89,16,18,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2118,s2126,trivial⟩

theorem s2296 : Excludes 12 6 26 0x5a3bab7a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5a3bab7a1519184668785641132301 0 [(20,0x0,0x5a3bab7a141519184668785641132301),(23,0x0,0x5a3bab177a1519184668785641132301),(69,0x0,0x455a3bab7a1519184668785641132301),(71,0x0,0x5a3bab477a1519184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(35,2,3,false,[2,4]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(54,16,26,true,[6]),(57,16,16,true,[9]),(58,16,26,true,[10]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(154,5,11,false,[1,5])]
    (by decide +kernel) ⟨s2102,s2119,s2127,s2123,trivial⟩

theorem s2297 : Excludes 12 6 26 0x3a5aab7a1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5aab7a1519184668785641132301 0 [(20,0x0,0x3a5aab7a141519184668785641132301),(23,0x0,0x3a5aab177a1519184668785641132301),(69,0x0,0x453a5aab7a1519184668785641132301),(71,0x0,0x3a5aab477a1519184668785641132301),(155,0x0,0x9b3a5aab7a1519184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(35,2,3,false,[2,4]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(54,21,23,true,[6]),(57,5,11,false,[1,5]),(105,20,21,true,[9])]
    (by decide +kernel) ⟨s2103,s2120,s2128,s2124,s2129,trivial⟩

theorem s2298 : Excludes 12 6 26 0x9b5aab7a1519184668785641132301 :=
  ChargeStep.useChild 0x9b5aab7a1519184668785641132301 0x9b5aab177a1519184668785641132301 0x0 1 (by decide +kernel) (s2122)

theorem s2299 : Excludes 12 6 26 0x3a5a4aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5a4aab1519184668785641132301 0 [(55,0x0,0x373a5a4aab1519184668785641132301),(59,0x0,0x3b5b453a5a1519184668785641132301),(123,0x0,0x3a5a4aab7a1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,16,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,16,false,[]),(54,21,23,true,[6]),(57,20,21,true,[9]),(86,4,5,false,[1,5]),(87,16,16,false,[5]),(89,16,18,false,[]),(91,0,1,false,[0]),(103,16,21,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2130,s2233,s2237,trivial⟩

theorem s2300 : Excludes 12 6 26 0x3b5b4aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b5b4aab1519184668785641132301 0 [(122,0x0,0x7a3b5b4aab1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,16,false,[]),(54,16,21,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,4,false,[]),(86,5,9,false,[1,5]),(87,5,9,false,[1,5]),(89,16,18,false,[]),(90,5,9,false,[1,5]),(103,16,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2131,trivial⟩

theorem s2301 : Excludes 12 6 26 0x7a5b4aab1519184668785641132301 :=
  ChargeStep.useChild 0x7a5b4aab1519184668785641132301 0x9b7a5b4aab1519184668785641132301 0x0 27 (by decide +kernel) (s2238)

theorem s2302 : Excludes 12 6 26 0x9b5b4aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b5b4aab1519184668785641132301 0 [(122,0x0,0x9b7a5b4aab1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,5,9,false,[1,5]),(87,5,9,false,[1,5]),(89,4,5,false,[1]),(90,5,9,false,[1,5]),(103,4,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,25,26,true,[9]),(154,25,26,true,[10])]
    (by decide +kernel) ⟨s2238,trivial⟩

theorem s2303 : Excludes 12 6 26 0x177a4aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x177a4aab1519184668785641132301 0 [(90,0x0,0x5a177a4aab1519184668785641132301),(91,0x0,0x5b177a4aab1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,23,9,false,[]),(87,4,5,false,[5]),(89,4,5,false,[]),(103,5,6,false,[6]),(105,20,21,true,[9]),(106,21,23,true,[10]),(107,21,23,true,[11]),(121,4,7,false,[]),(122,4,5,false,[]),(123,4,5,false,[]),(154,4,5,true,[10]),(155,16,18,true,[3,11]),(171,4,7,false,[])]
    (by decide +kernel) ⟨s2132,s2239,trivial⟩

theorem s2304 : Excludes 12 6 26 0x5a7a4aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5a7a4aab1519184668785641132301 0 [(23,0x0,0x5a177a4aab1519184668785641132301),(58,0x0,0x3a5a7a4aab1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,5,9,false,[1,5]),(89,4,5,false,[1]),(91,4,7,false,[7]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[3,10]),(155,16,18,true,[3,11]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s2132,s2133,trivial⟩

theorem s2305 : Excludes 12 6 26 0x373a5aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x373a5aab1519184668785641132301 0 [(19,0x0,0x13373a5aab1519184668785641132301),(20,0x0,0x373a5aab141519184668785641132301),(52,0x0,0x34373a5aab1519184668785641132301),(53,0x0,0x35373a5aab1519184668785641132301),(69,0x0,0x45373a5aab1519184668785641132301)] [] [(2,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(103,20,23,true,[7,9]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,21,true,[9]),(123,21,22,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2134,s2105,s2135,s2136,s2137,trivial⟩

theorem s2306 : Excludes 12 6 26 0x453a5aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x453a5aab1519184668785641132301 0 [(55,0x0,0x45373a5aab1519184668785641132301),(123,0x0,0x453a5aab7a1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,21,23,true,[6]),(57,5,10,false,[1]),(59,5,9,false,[1]),(86,16,10,false,[]),(87,16,4,false,[5]),(89,16,18,false,[]),(91,0,1,false,[0]),(103,16,21,false,[]),(105,16,10,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨s2137,s2128,trivial⟩

theorem s2307 : Excludes 12 6 26 0x453b5bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x453b5bab1519184668785641132301 0 [(87,0x0,0x57453b5bab1519184668785641132301),(122,0x0,0x7a453b5bab1519184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,21,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,16,false,[]),(86,5,9,false,[1]),(89,16,18,false,[]),(90,21,22,false,[]),(103,16,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2138,s2139,trivial⟩

theorem s2308 : Excludes 12 6 26 0x7a3b5bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a3b5bab1519184668785641132301 0 [(20,0x0,0x7a3b5bab141519184668785641132301),(23,0x0,0x177a3b5bab1519184668785641132301),(69,0x0,0x7a453b5bab1519184668785641132301),(71,0x0,0x477a3b5bab1519184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(35,2,3,false,[2,4]),(37,2,3,false,[2,4]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(53,16,16,false,[]),(54,16,21,true,[6]),(57,16,16,true,[9]),(58,16,7,false,[7]),(86,5,9,false,[1,5]),(89,16,18,false,[]),(90,5,9,false,[1,5]),(105,20,21,true,[9]),(106,21,10,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2106,s2240,s2139,s2140,trivial⟩

theorem s2309 : Excludes 12 6 26 0x57455bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x57455bab1519184668785641132301 0 [(5,0x0,0x557455bab1519184668785641132301),(21,0x0,0x1557455bab1519184668785641132301),(37,0x2,0x557455bab1519184668785641132301),(55,0x0,0x3757455bab1519184668785641132301),(59,0x0,0x57453b5bab1519184668785641132301),(155,0x0,0x579b5b4aab1519184668785641132301)] [] [(2,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(103,21,23,true,[7]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,5,7,false,[1,5]),(122,21,22,true,[11]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2141,s2241,s2141,s2142,s2138,s2210,trivial⟩

theorem s2310 : Excludes 12 6 26 0x7a455bab1519184668785641132301 :=
  ChargeStep.useChild 0x7a455bab1519184668785641132301 0x9b7a5b4aab1519184668785641132301 0x0 27 (by decide +kernel) (s2238)

theorem s2311 : Excludes 12 6 26 0x477a5bab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x477a5bab1519184668785641132301 0 [(23,0x0,0x477a5bab141519184668785641132301),(59,0x0,0x477a3b5bab1519184668785641132301),(155,0x0,0x9b477a5bab1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,5,9,false,[1,5]),(87,4,5,false,[1,5]),(89,4,5,false,[1]),(90,5,9,false,[1,5]),(103,4,21,false,[]),(105,16,10,true,[3,9]),(106,21,10,false,[]),(121,4,7,false,[7]),(122,0,1,false,[0]),(154,20,21,true,[10])]
    (by decide +kernel) ⟨s2225,s2140,s2143,trivial⟩

theorem s2312 : Excludes 12 6 26 0x9b7a5bab1519184668785641132301 :=
  ChargeStep.useChild 0x9b7a5bab1519184668785641132301 0x9b7a5b4aab1519184668785641132301 0x0 4 (by decide +kernel) (s2238)

theorem s2313 : Excludes 12 6 26 0x5a177aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5a177aab1519184668785641132301 0 [(58,0x0,0x3a5a177aab1519184668785641132301),(69,0x0,0x455a177aab1519184668785641132301),(71,0x0,0x5a477aab141519184668785641132301)] [] [(2,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(7,0,1,false,[0,4]),(9,0,1,false,[0,4]),(10,0,1,false,[0,4]),(11,0,1,false,[0,4]),(37,2,3,false,[2,4]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,2,3,false,[2,4]),(42,2,3,false,[2,4]),(43,2,3,false,[2,4]),(86,5,9,false,[5]),(87,4,5,false,[4,5]),(89,4,5,false,[4]),(91,4,7,false,[4]),(103,5,6,false,[4,6]),(105,16,10,true,[3,9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(121,4,7,false,[4]),(123,4,5,false,[4]),(154,16,21,true,[3,10]),(155,16,18,true,[3,11]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s2144,s2145,s2227,trivial⟩

theorem s2314 : Excludes 12 6 26 0x5a477aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x5a477aab1519184668785641132301 0 [(23,0x0,0x5a477aab141519184668785641132301),(58,0x0,0x3a5a477aab1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,5,9,false,[1,5]),(87,4,5,false,[1,5]),(89,4,5,false,[1]),(91,4,7,false,[7]),(103,4,21,false,[]),(105,16,10,true,[3,9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(121,4,7,false,[7]),(122,0,1,false,[0]),(123,0,1,false,[0]),(154,16,4,true,[3,10]),(155,16,18,true,[3,11]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s2227,s2146,trivial⟩

theorem s2315 : Excludes 12 6 26 0x3a5a7aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x3a5a7aab1519184668785641132301 0 [(59,0,0x3b3a5a7aab1519184668785641132301),(20,0x0,0x3a5a7aab141519184668785641132301),(23,0x0,0x3a5a177aab1519184668785641132301),(69,0x0,0x453a5a7aab1519184668785641132301),(71,0x0,0x3a5a477aab1519184668785641132301)] [] [(2,0,1,false,[0,4]),(3,0,1,false,[0,4]),(5,0,1,false,[0,4]),(6,0,1,false,[0,4]),(9,0,1,false,[0,4]),(11,0,1,false,[0,4]),(35,2,3,false,[2,4]),(37,16,21,false,[2]),(38,2,3,false,[2,4]),(41,16,21,false,[]),(43,2,3,false,[2,4]),(53,16,16,false,[]),(54,21,23,true,[6]),(57,16,21,true,[9]),(86,5,9,false,[1,5]),(89,16,18,false,[]),(91,16,7,false,[7]),(105,20,21,true,[9]),(107,21,23,true,[11]),(155,16,18,true,[11])]
    (by decide +kernel) ⟨charge validSix 0x3b3a5a7aab1519184668785641132301 26 27 false 4 11 (by decide +kernel),s2107,s2144,s2147,s2146,trivial⟩

theorem s2316 : Excludes 12 6 26 0x455a7aab1519184668785641132301 :=
  LayerReplay.replay validSix complete 0x455a7aab1519184668785641132301 0 [(23,0x0,0x455a177aab1519184668785641132301),(58,0x0,0x453a5a7aab1519184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(11,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(43,2,3,false,[2]),(86,5,9,false,[1]),(89,4,5,false,[1]),(90,0,1,false,[0]),(91,4,7,false,[7]),(105,20,21,true,[9]),(106,20,21,true,[9,10]),(107,21,23,true,[11]),(154,16,4,true,[3,10]),(155,16,18,true,[3,11]),(171,21,22,true,[11])]
    (by decide +kernel) ⟨s2145,s2147,trivial⟩

theorem s2317 : Excludes 12 6 26 0x7b3a5a141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x7b3a5a141a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(52,16,4,false,[]),(54,16,26,true,[6]),(57,16,26,true,[9]),(59,16,26,true,[11]),(70,16,9,false,[]),(75,4,9,false,[4]),(105,20,21,true,[9]),(107,21,23,true,[11]),(155,20,21,true,[11])]
    (by decide +kernel) trivial

theorem s2318 : Excludes 12 6 26 0x3b7b5b141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b5b141a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(52,4,9,false,[3]),(54,16,27,true,[6]),(57,16,4,true,[9]),(58,16,27,true,[10]),(70,16,9,false,[]),(74,0,1,false,[0]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2319 : Excludes 12 6 26 0x3bab5b141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab5b141a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(52,16,4,false,[]),(54,16,21,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,16,false,[]),(70,16,9,false,[]),(71,4,21,false,[4]),(74,16,9,false,[4]),(103,16,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2320 : Excludes 12 6 26 0x5a3bab141a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x5a3bab141a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(36,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(52,16,4,false,[]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,18,true,[9]),(58,16,5,false,[5]),(70,16,9,false,[]),(71,4,21,false,[4]),(74,4,9,false,[4]),(103,16,21,false,[]),(105,20,21,true,[9]),(106,23,11,false,[5]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2321 : Excludes 12 6 26 0x7b453a5a1a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x7b453a5a1a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(53,16,4,false,[]),(54,16,26,true,[6]),(57,16,26,true,[9]),(59,16,26,true,[11]),(86,16,5,false,[]),(89,16,18,false,[]),(91,4,5,false,[5]),(105,20,21,true,[9]),(107,21,23,true,[11]),(155,20,21,true,[11])]
    (by decide +kernel) trivial

theorem s2322 : Excludes 12 6 26 0x477b3a5a1a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x477b3a5a1a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(11,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(43,2,3,false,[2]),(54,16,26,true,[6]),(55,4,7,false,[3]),(57,16,26,true,[9]),(59,16,26,true,[11]),(103,16,21,false,[]),(105,20,21,true,[9]),(107,21,23,true,[11]),(121,16,18,false,[]),(123,0,1,false,[0]),(155,20,21,true,[11])]
    (by decide +kernel) trivial

theorem s2323 : Excludes 12 6 26 0x3b7b455b1a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b7b455b1a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,27,true,[6]),(57,16,4,true,[9]),(58,16,27,true,[10]),(86,16,5,false,[]),(89,16,18,false,[]),(90,4,5,false,[5]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2324 : Excludes 12 6 26 0x3bab455b1a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab455b1a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,21,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,16,false,[]),(86,16,5,false,[]),(87,4,5,false,[5]),(89,16,18,false,[]),(90,16,5,false,[5]),(103,16,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2325 : Excludes 12 6 26 0x4a3bab5b1a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x4a3bab5b1a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,21,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,4,false,[]),(103,16,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2326 : Excludes 12 6 26 0x5a4a3bab1a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x5a4a3bab1a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,18,true,[9]),(58,16,26,true,[10]),(103,16,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2327 : Excludes 12 6 26 0x455a3bab1a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x455a3bab1a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,16,4,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,18,true,[9]),(58,16,5,false,[]),(86,16,5,false,[]),(87,16,4,false,[5]),(89,16,18,false,[]),(90,0,1,false,[0]),(103,16,21,false,[]),(105,16,11,true,[9]),(106,23,11,false,[]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2328 : Excludes 12 6 26 0x3bab7b455a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3bab7b455a19184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,4,26,false,[]),(21,4,5,false,[1]),(22,21,23,true,[6]),(26,26,27,true,[10]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,26,true,[6]),(57,16,16,true,[9]),(58,16,16,false,[]),(86,16,5,false,[]),(89,16,18,false,[]),(90,16,5,false,[5]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2329 : Excludes 12 6 26 0x9bab7b455a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x9bab7b455a19184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(21,4,5,false,[1]),(22,21,23,true,[6]),(25,4,26,false,[]),(26,26,27,true,[10]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(89,4,5,false,[5]),(90,4,5,false,[5]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,false,[])]
    (by decide +kernel) trivial

theorem s2330 : Excludes 12 6 26 0x11aab455a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x11aab455a19184668785641132301 1 [(23,0x0,0x17011aab455a19184668785641132301),(59,0x0,0x3b011aab455a19184668785641132301),(155,0x0,0x9b011aab455a19184668785641132301)] [] [(18,0,1,false,[1]),(21,4,5,false,[1]),(22,21,23,true,[6]),(25,0,1,false,[]),(26,0,1,false,[]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[5]),(90,4,5,false,[5]),(103,4,21,false,[]),(105,16,11,true,[3,9]),(106,21,23,true,[10]),(121,16,18,true,[3]),(122,26,27,true,[10,11]),(154,4,11,false,[])]
    (by decide +kernel) ⟨s2148,s2149,s2150,trivial⟩

theorem s2331 : Excludes 12 6 26 0x3b1aab455a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b1aab455a19184668785641132301 0 [(1,0x0,0x3b011aab455a19184668785641132301),(18,0x1202,0x3b011aab455a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,9,false,[1]),(86,16,5,false,[]),(87,4,5,false,[5]),(89,16,18,false,[]),(90,4,5,false,[5]),(103,16,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,16,11,false,[1])]
    (by decide +kernel) ⟨s2149,s2149,trivial⟩

theorem s2332 : Excludes 12 6 26 0x9b1aab455a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b1aab455a19184668785641132301 0 [(1,0x0,0x9b011aab455a19184668785641132301),(18,0x1202,0x9b011aab455a19184668785641132301)] [] [(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(37,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(87,4,5,false,[5]),(89,4,5,false,[5]),(90,4,5,false,[5]),(103,4,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,25,26,true,[9]),(122,26,27,true,[10]),(154,25,26,true,[10])]
    (by decide +kernel) ⟨s2150,s2150,trivial⟩

theorem s2333 : Excludes 12 6 26 0x7a3bab455a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a3bab455a19184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,4,26,false,[]),(21,4,5,false,[1]),(22,21,23,true,[6]),(26,26,27,true,[10]),(35,2,3,false,[2]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(53,16,4,false,[]),(54,16,26,true,[6]),(57,16,16,true,[9]),(58,16,7,false,[7]),(86,16,5,false,[]),(89,16,18,false,[]),(90,4,5,false,[5]),(105,20,21,true,[9]),(106,21,11,false,[7]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2334 : Excludes 12 6 26 0x9b7aab455a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b7aab455a19184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(5,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(21,4,5,false,[1]),(22,21,23,true,[6]),(25,4,26,false,[]),(26,26,27,true,[10]),(37,2,3,false,[2]),(38,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(86,4,5,false,[5]),(89,4,5,false,[5]),(90,4,5,false,[5]),(105,20,21,true,[9]),(106,21,11,false,[7]),(154,25,26,true,[10])]
    (by decide +kernel) trivial

theorem s2335 : Excludes 12 6 26 0x11aab7b5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x11aab7b5a19184668785641132301 1 [(58,0,0x3a011aab7b5a19184668785641132301),(59,0,0x3b011aab7b5a19184668785641132301),(155,0,0x9b011aab7b5a19184668785641132301)] [] [(18,0,1,false,[1,4]),(22,21,23,true,[6]),(25,0,1,false,[4]),(26,0,1,false,[4]),(38,2,3,false,[2,4]),(41,2,3,false,[2,4]),(42,2,3,false,[2,4]),(69,26,27,true,[10,11]),(71,26,27,true,[10,11]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,5,10,false,[5])]
    (by decide +kernel) ⟨charge validSix 0x3a011aab7b5a19184668785641132301 26 27 false 4 11 (by decide +kernel),charge validSix 0x3b011aab7b5a19184668785641132301 26 27 false 4 10 (by decide +kernel),charge validSix 0x9b011aab7b5a19184668785641132301 26 27 false 4 10 (by decide +kernel),trivial⟩

theorem s2336 : Excludes 12 6 26 0x4a3bab7b5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x4a3bab7b5a19184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,4,26,false,[]),(22,21,23,true,[6]),(26,26,27,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,26,true,[6]),(57,16,16,true,[9]),(58,16,4,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2337 : Excludes 12 6 26 0x9b4aab7b5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b4aab7b5a19184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(22,21,23,true,[6]),(25,4,26,false,[]),(26,26,27,true,[10]),(38,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,25,26,true,[10])]
    (by decide +kernel) trivial

theorem s2338 : Excludes 12 6 26 0x17011aab5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x17011aab5a19184668785641132301 1 [(20,0x0,0x1417011aab5a19184668785641132301),(21,0x0,0x1517011aab5a19184668785641132301),(59,0x0,0x3b17011aab5a19184668785641132301),(69,0x0,0x17011aab455a19184668785641132301),(155,0x0,0x9b17011aab5a19184668785641132301)] [] [(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,2,3,false,[2,4]),(42,2,3,false,[2,4]),(103,16,17,true,[3,7]),(105,16,11,true,[3,9]),(106,21,23,true,[10]),(121,16,17,true,[3,9]),(122,16,17,true,[3,10]),(154,0,11,false,[1])]
    (by decide +kernel) ⟨s2151,s2152,s2153,s2148,s2242,trivial⟩

theorem s2339 : Excludes 12 6 26 0x3b011aab5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b011aab5a19184668785641132301 1 [(122,0,0x7a3b011aab5a19184668785641132301),(23,0x0,0x3b17011aab5a19184668785641132301),(69,0x0,0x3b011aab455a19184668785641132301)] [] [(18,0,1,false,[1,4]),(19,4,26,false,[4]),(22,21,23,true,[6]),(25,0,1,false,[4]),(26,0,1,false,[4]),(35,2,3,false,[2,4]),(38,2,3,false,[2,4]),(39,2,3,false,[2,4]),(41,16,21,false,[]),(42,2,3,false,[2,4]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,9,false,[]),(103,16,21,false,[]),(105,16,11,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(154,16,11,false,[])]
    (by decide +kernel) ⟨charge validSix 0x7a3b011aab5a19184668785641132301 26 27 false 4 10 (by decide +kernel),s2153,s2149,trivial⟩

theorem s2340 : Excludes 12 6 26 0x7a011aab5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a011aab5a19184668785641132301 1 [(58,0,0x3a7a011aab5a19184668785641132301),(59,0,0x3b7a011aab5a19184668785641132301),(155,0,0x9b7a011aab5a19184668785641132301)] [] [(18,0,1,false,[1,4]),(22,21,23,true,[6]),(25,0,1,false,[4]),(26,0,1,false,[4]),(38,2,3,false,[2,4]),(41,2,3,false,[2,4]),(42,2,3,false,[2,4]),(69,26,27,true,[10,11]),(71,26,27,true,[10,11]),(105,16,11,true,[3,9]),(106,20,23,true,[9,10]),(154,7,11,false,[7])]
    (by decide +kernel) ⟨charge validSix 0x3a7a011aab5a19184668785641132301 26 27 false 4 11 (by decide +kernel),charge validSix 0x3b7a011aab5a19184668785641132301 26 27 false 4 10 (by decide +kernel),charge validSix 0x9b7a011aab5a19184668785641132301 26 27 false 4 10 (by decide +kernel),trivial⟩

theorem s2341 : Excludes 12 6 26 0x9b011aab5a19184668785641132301 :=
  ChargeStep.useChild 0x9b011aab5a19184668785641132301 0x9b011aab455a19184668785641132301 0x0 4 (by decide +kernel) (s2150)

theorem s2342 : Excludes 12 6 26 0x3b141aab5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x3b141aab5a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(36,0,1,false,[0,2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(52,16,4,false,[]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,9,false,[]),(70,16,4,false,[4]),(71,16,4,false,[4]),(74,0,1,false,[0]),(103,16,21,false,[]),(105,16,11,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,16,11,false,[])]
    (by decide +kernel) trivial

theorem s2343 : Excludes 12 6 26 0x9b141aab5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x9b141aab5a19184668785641132301 0 [] [] [(2,0,1,false,[0]),(4,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(36,0,1,false,[0,2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(70,4,4,false,[4]),(71,4,4,false,[4]),(73,0,1,false,[0]),(74,0,1,false,[0]),(103,4,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,25,26,true,[9]),(122,26,27,true,[10]),(154,25,26,true,[10])]
    (by decide +kernel) trivial

theorem s2344 : Excludes 12 6 26 0x1a4a3bab5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x1a4a3bab5a19184668785641132301 0 [(1,0x0,0x11a4a3bab5a19184668785641132301),(18,0x1202,0x11a4a3bab5a19184668785641132301)] [] [(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,26,true,[6]),(55,16,26,true,[7]),(57,16,16,true,[9]),(58,16,26,true,[10]),(103,16,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,false,[]),(122,26,27,true,[10]),(154,4,11,false,[1])]
    (by decide +kernel) ⟨s2154,s2154,trivial⟩

theorem s2345 : Excludes 12 6 26 0x7a4a3bab5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x7a4a3bab5a19184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,4,26,false,[]),(22,21,23,true,[6]),(26,26,27,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,26,true,[6]),(57,16,16,true,[9]),(58,16,26,true,[10]),(105,20,21,true,[9]),(106,21,23,true,[10]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2346 : Excludes 12 6 26 0x477a3bab5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x477a3bab5a19184668785641132301 0 [] [] [(1,0,1,false,[0]),(2,0,1,false,[0]),(3,0,1,false,[0]),(6,0,1,false,[0]),(7,0,1,false,[0]),(9,0,1,false,[0]),(10,0,1,false,[0]),(18,2,3,false,[1]),(19,4,26,false,[]),(22,21,23,true,[6]),(23,16,4,false,[1]),(26,26,27,true,[10]),(35,2,3,false,[2]),(38,2,3,false,[2]),(39,16,4,false,[2]),(41,16,21,false,[]),(42,2,3,false,[2]),(54,16,26,true,[6]),(55,16,4,false,[]),(57,16,16,true,[9]),(58,16,7,false,[]),(103,16,21,false,[]),(105,16,11,true,[9]),(106,21,11,false,[]),(121,16,18,false,[]),(122,0,1,false,[0]),(154,20,21,true,[10])]
    (by decide +kernel) trivial

theorem s2347 : Excludes 12 6 26 0x11a4aab5a19184668785641132301 :=
  LayerReplay.replay validSix complete 0x11a4aab5a19184668785641132301 1 [(23,0x0,0x17011a4aab5a19184668785641132301),(59,0x0,0x11a4a3bab5a19184668785641132301),(155,0x0,0x9b011aab455a19184668785641132301)] [] [(18,0,1,false,[1]),(22,21,23,true,[6]),(25,0,1,false,[]),(26,0,1,false,[]),(38,2,3,false,[2]),(39,2,3,false,[2]),(41,2,3,false,[2]),(42,2,3,false,[2]),(103,4,21,false,[]),(105,20,21,true,[9]),(106,21,23,true,[10]),(121,16,18,true,[3]),(122,26,27,true,[10,11]),(154,4,11,false,[])]
    (by decide +kernel) ⟨s2243,s2154,s2150,trivial⟩

#print axioms s2347
end JointLayer
