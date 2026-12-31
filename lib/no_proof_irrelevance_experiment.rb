# frozen_string_literal: true

require_relative "checker"

module MiniLean
  module Experiments
    # Opt-in comparison experiment. The normal Checker class and its methods
    # stay untouched; only instances of this subclass skip the proof shortcut.
    class NoProofIrrelevanceChecker < Checker
      private

      def compare_proofs(_left, _right, _context)
        nil
      end
    end
  end
end
