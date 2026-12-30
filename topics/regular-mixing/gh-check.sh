#!/bin/bash
for terms in '"van der Laan" "regularity" "Markovian decision rules"' '"optimal mixing of Markov decision rules"' '"S0269964811000039"' '"blind MDP" "threshold" "two states"' '"Sturmian" "Markov decision"' '"multimodular" "regular sequences"' '"balanced words" "blind" "Markov decision"' '"threshold policy" "mechanical words"' '"two-state" "regular policies" "Markov"' ; do
for thing in issues repos code ; do
 echo "=== $thing $terms"
 gh search "$thing" "$terms" --limit 12 --json url --jq '.[].url'
 sleep 2.3
done
done
